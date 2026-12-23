import RatsolTest.Vault.Code
import Ratsol
import Ratsol.Layout.Mapping
import Ratsol.Yul.Memory

/-!
# Vault example: `withdraw`

The theorems run `callDispatcher` on Vault's complete runtime Yul, as for Owner: selector switch,
`callvalue` check, ABI decoding, the slot computation `keccak256(0, 64)` (twice), the balance check,
the storage update and `return`.

Symbolic: the contract's storage `σ` (so every balance), the caller, the amount `n` and, where
stated, `msg.value`. The balance of `a` is the word at `mappingSlot 0 a` (`Ratsol.Layout.Mapping`),
the slot Solidity's layout gives `balances[a]`. The fuel is 100.

- `withdrawTooMuchReverts`: withdrawing more than the caller's balance reverts, for any `msg.value`.
- `withdrawDebits`: withdrawing at most the balance, with `msg.value = 0`, succeeds and leaves the
  caller's balance reduced by `n`.
- `withdrawKeepsOtherSlots`: the same call leaves every other storage slot as it was. This needs no
  assumption about keccak256.
- `withdrawKeepsOtherBalances`: the same call leaves every other user's balance as it was. This one
  needs collision freedom (`MappingSlotsInjective 1`: Vault has one static slot, the mapping's own),
  taken as a hypothesis; without it, another user's slot could be the caller's.
- `withdrawValueReverts`: `withdraw` is not payable.

Control: `mutantWithdrawTooMuchWraps` proves that in `VaultBuggy` (the balance check removed),
withdrawing more than the balance succeeds and wraps the balance around, so
`withdrawTooMuchReverts` depends on the check in the code.

Every theorem that runs the code is proved by symbolic execution alone (`vc_prove`);
`withdrawTooMuchReverts` and `withdrawKeepsOtherBalances` follow from them.
-/

namespace RatsolTest.Vault

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout

/-! ## Balances and outcomes -/

/-- The balance of `a` in storage `σ`: the word at `balances[a]`'s slot (0 if absent). -/
@[vc_unfold] def balanceOf (σ : Storage) (a : AccountAddress) : UInt256 :=
  (σ.find? (mappingSlot (.ofNat 0) (.ofNat a.val))).getD (.ofNat 0)

/-- The balance of `a` after the call; `none` if the call failed. -/
@[vc_unfold] def balanceAfter (a : AccountAddress)
    (r : Except EvmYul.Yul.Exception (EvmYul.Yul.State × List EvmYul.Literal)) : Option UInt256 :=
  slotAfter (mappingSlot (.ofNat 0) (.ofNat a.val)) r

/-! ## Withdrawing too much -/

/-- With `msg.value = 0`, withdrawing more than the balance reverts. -/
theorem withdrawTooMuchRevertsClean (σ : Storage) (caller : AccountAddress) (n : Nat)
    (hn : n < 2 ^ 256) (h : (balanceOf σ caller).toNat < n) :
    callReverted (callDispatcher 100 .none
      (txStateWith vaultCode σ caller ⟨0⟩ (calldataOf selWithdraw [n]))) = true := by
  vc_prove

#assert_proved withdrawTooMuchRevertsClean

/-- `withdraw` is not payable: any `msg.value ≠ 0` reverts, whatever the amount. -/
theorem withdrawValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256) (n : Nat)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith vaultCode σ caller value (calldataOf selWithdraw [n]))) = true := by
  vc_prove

#assert_proved withdrawValueReverts

/-- Withdrawing more than the balance reverts, for any `msg.value`. -/
theorem withdrawTooMuchReverts (σ : Storage) (caller : AccountAddress) (value : UInt256) (n : Nat)
    (hn : n < 2 ^ 256) (h : (balanceOf σ caller).toNat < n) :
    callReverted (callDispatcher 100 .none
      (txStateWith vaultCode σ caller value (calldataOf selWithdraw [n]))) = true := by
  by_cases hv : value = UInt256.ofNat 0
  · subst hv; exact withdrawTooMuchRevertsClean σ caller n hn h
  · exact withdrawValueReverts σ caller value n hv

#assert_proved withdrawTooMuchReverts

/-! ## Withdrawing at most the balance -/

/-- Withdrawing at most the balance succeeds, and the caller's balance goes down by `n`. When the
whole balance is withdrawn the new word is 0 and `sstore` erases the slot, which reads as 0. -/
theorem withdrawDebits (σ : Storage) (caller : AccountAddress) (n : Nat)
    (h : n ≤ (balanceOf σ caller).toNat) :
    balanceAfter caller (callDispatcher 100 .none
      (txStateWith vaultCode σ caller ⟨0⟩ (calldataOf selWithdraw [n])))
      = some (.ofNat ((balanceOf σ caller).toNat - n)) := by
  vc_prove

#assert_proved withdrawDebits

/-- Withdrawing at most the balance leaves every slot other than the caller's balance as it was. No
assumption about keccak256 is needed. -/
theorem withdrawKeepsOtherSlots (σ : Storage) (caller : AccountAddress) (n : Nat) (k : UInt256)
    (h : n ≤ (balanceOf σ caller).toNat) (hk : k ≠ mappingSlot (.ofNat 0) (.ofNat caller.val)) :
    slotAfter k (callDispatcher 100 .none
      (txStateWith vaultCode σ caller ⟨0⟩ (calldataOf selWithdraw [n])))
      = some ((σ.find? k).getD (.ofNat 0)) := by
  vc_prove

#assert_proved withdrawKeepsOtherSlots

/-- Withdrawing at most the balance leaves every other user's balance as it was, assuming keccak256
gives different users different slots. -/
theorem withdrawKeepsOtherBalances (hinj : MappingSlotsInjective 1) (σ : Storage)
    (caller other : AccountAddress) (n : Nat) (h : n ≤ (balanceOf σ caller).toNat)
    (ho : other ≠ caller) :
    balanceAfter other (callDispatcher 100 .none
      (txStateWith vaultCode σ caller ⟨0⟩ (calldataOf selWithdraw [n])))
      = some (balanceOf σ other) :=
  withdrawKeepsOtherSlots σ caller n _ h (hinj.addr_ne (by decide) ho)

#assert_proved withdrawKeepsOtherBalances

/-- The collision-freedom hypothesis has a model, so the theorem above is not vacuous by its form. -/
example : ∃ f, SlotsInjective f 1 := slotsInjective_satisfiable 1 (by decide)

#assert_proved slotsInjective_satisfiable

/-! ## Control: the mutant -/

/-- In `VaultBuggy`, withdrawing more than the balance succeeds and the balance wraps around to
`b + 2^256 - n`. -/
theorem mutantWithdrawTooMuchWraps (σ : Storage) (caller : AccountAddress) (n : Nat)
    (hn : n < 2 ^ 256) (h : (balanceOf σ caller).toNat < n) :
    balanceAfter caller (callDispatcher 100 .none
      (txStateWith vaultBuggyCode σ caller ⟨0⟩ (calldataOf selWithdraw [n])))
      = some (.ofNat ((balanceOf σ caller).toNat + 2 ^ 256 - n)) := by
  vc_prove

#assert_proved mutantWithdrawTooMuchWraps

end RatsolTest.Vault
