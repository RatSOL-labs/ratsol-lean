import RatsolTest.Vault.Code
import RatsolTest.Owner.Dispatcher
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
-/

namespace RatsolTest.Vault

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout
  RatsolTest.Owner

/-! ## Balances and outcomes -/

/-- The balance of `a` in storage `σ`: the word at `balances[a]`'s slot (0 if absent). -/
def balanceOf (σ : Storage) (a : AccountAddress) : UInt256 :=
  (σ.find? (mappingSlot (.ofNat 0) (.ofNat a.val))).getD (.ofNat 0)

/-- The contract's storage after the call; `none` if the call failed. -/
def storageAfter : Except EvmYul.Yul.Exception (EvmYul.Yul.State × List EvmYul.Literal) → Option Storage
  | .error (.YulHalt s _) => (s.toSharedState.accountMap.find? contractAddr).map (·.storage)
  | .ok (s, _) => (s.toSharedState.accountMap.find? contractAddr).map (·.storage)
  | _ => none

/-- The word in slot `k` after the call (0 if absent); `none` if the call failed. -/
def slotAfter (k : UInt256) (r : Except EvmYul.Yul.Exception (EvmYul.Yul.State × List EvmYul.Literal)) :
    Option UInt256 :=
  (storageAfter r).map fun st => (st.find? k).getD (.ofNat 0)

/-- The balance of `a` after the call; `none` if the call failed. -/
def balanceAfter (a : AccountAddress)
    (r : Except EvmYul.Yul.Exception (EvmYul.Yul.State × List EvmYul.Literal)) : Option UInt256 :=
  slotAfter (mappingSlot (.ofNat 0) (.ofNat a.val)) r

theorem ofNat_toNat (a : UInt256) : UInt256.ofNat a.toNat = a :=
  ext' (by rw [val_ofNat]; exact Nat.mod_eq_of_lt a.val.isLt)

/-- `sub(b, n)` for `n ≤ b`, as `yul_exec` leaves it. -/
theorem sub_mod (b n : Nat) (h : n ≤ b) (hb : b < 2 ^ 256) : (b + (2 ^ 256 - n)) % 2 ^ 256 = b - n := by
  omega

/-- `yul_exec` with the memory and `keccak256` lemmas the slot computation needs. -/
syntax (name := vaultExec) "vault_exec" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

macro_rules
  | `(tactic| vault_exec [$extra,*]) => `(tactic|
      yul_exec [$extra,*, mstore_memory_eq, keccak256_fst, keccak256_memory, write_empty_64,
        write_words_0, write_words_32, read_words_64, mappingSlot_fold])

/-! ## Withdrawing too much -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- With `msg.value = 0`, withdrawing more than the balance reverts. -/
theorem withdrawTooMuchRevertsClean (σ : Storage) (caller : AccountAddress) (n : Nat)
    (hn : n < 2 ^ 256) (h : (balanceOf σ caller).toNat < n) :
    callReverted (callDispatcher 100 .none
      (txStateWith vaultCode σ caller ⟨0⟩ (calldataOf selWithdraw [n]))) = true := by
  have hb : balanceOf σ caller = .ofNat (balanceOf σ caller).toNat := (ofNat_toNat _).symm
  generalize (balanceOf σ caller).toNat = b at hb h
  have hb256 : b % 2 ^ 256 = b := Nat.mod_eq_of_lt (by omega)
  have h256 : n % 2 ^ 256 = n := Nat.mod_eq_of_lt hn
  have hlt : (b < n) = True := eq_true h
  simp only [Nat.reducePow] at h256 hb256
  simp only [balanceOf] at hb
  simp only [callReverted, callDispatcher, txStateWith, vaultCode, selWithdraw]
  vault_exec [h256, hb256, hb, hlt]

#assert_proved withdrawTooMuchRevertsClean

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `withdraw` is not payable: any `msg.value ≠ 0` reverts, whatever the amount. -/
theorem withdrawValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256) (n : Nat)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith vaultCode σ caller value (calldataOf selWithdraw [n]))) = true := by
  simp only [callReverted, callDispatcher, txStateWith, vaultCode, selWithdraw]
  yul_exec [hv]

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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Withdrawing at most the balance succeeds, and the caller's balance goes down by `n`. When the
whole balance is withdrawn the new word is 0 and `sstore` erases the slot, which reads as 0. -/
theorem withdrawDebits (σ : Storage) (caller : AccountAddress) (n : Nat)
    (h : n ≤ (balanceOf σ caller).toNat) :
    balanceAfter caller (callDispatcher 100 .none
      (txStateWith vaultCode σ caller ⟨0⟩ (calldataOf selWithdraw [n])))
      = some (.ofNat ((balanceOf σ caller).toNat - n)) := by
  have hb : balanceOf σ caller = .ofNat (balanceOf σ caller).toNat := (ofNat_toNat _).symm
  have hlt' : (balanceOf σ caller).toNat < 2 ^ 256 := (balanceOf σ caller).val.isLt
  generalize (balanceOf σ caller).toNat = b at hb h hlt' ⊢
  have hb256 : b % 2 ^ 256 = b := Nat.mod_eq_of_lt hlt'
  have h256 : n % 2 ^ 256 = n := Nat.mod_eq_of_lt (by omega)
  have hlt : (b < n) = False := eq_false (by omega)
  have hsub := sub_mod b n h hlt'
  simp only [Nat.reducePow] at h256 hb256 hsub
  simp only [balanceOf] at hb
  simp only [balanceAfter, slotAfter, storageAfter, callDispatcher, txStateWith, vaultCode, selWithdraw]
  vault_exec [h256, hb256, hb, hlt, hsub]
  exact Account.getD_find?_updateStorage _ _ _

#assert_proved withdrawDebits

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Withdrawing at most the balance leaves every slot other than the caller's balance as it was. No
assumption about keccak256 is needed. -/
theorem withdrawKeepsOtherSlots (σ : Storage) (caller : AccountAddress) (n : Nat) (k : UInt256)
    (h : n ≤ (balanceOf σ caller).toNat) (hk : k ≠ mappingSlot (.ofNat 0) (.ofNat caller.val)) :
    slotAfter k (callDispatcher 100 .none
      (txStateWith vaultCode σ caller ⟨0⟩ (calldataOf selWithdraw [n])))
      = some ((σ.find? k).getD (.ofNat 0)) := by
  have hb : balanceOf σ caller = .ofNat (balanceOf σ caller).toNat := (ofNat_toNat _).symm
  have hlt' : (balanceOf σ caller).toNat < 2 ^ 256 := (balanceOf σ caller).val.isLt
  generalize (balanceOf σ caller).toNat = b at hb h hlt'
  have hb256 : b % 2 ^ 256 = b := Nat.mod_eq_of_lt hlt'
  have h256 : n % 2 ^ 256 = n := Nat.mod_eq_of_lt (by omega)
  have hlt : (b < n) = False := eq_false (by omega)
  simp only [Nat.reducePow] at h256 hb256
  simp only [balanceOf] at hb
  simp only [slotAfter, storageAfter, callDispatcher, txStateWith, vaultCode, selWithdraw]
  vault_exec [h256, hb256, hb, hlt]
  rw [Account.find?_updateStorage_of_ne _ _ hk]

#assert_proved withdrawKeepsOtherSlots

/-- Withdrawing at most the balance leaves every other user's balance as it was, assuming keccak256
gives different users different slots. -/
theorem withdrawKeepsOtherBalances (hinj : MappingSlotsInjective 1) (σ : Storage)
    (caller other : AccountAddress) (n : Nat) (h : n ≤ (balanceOf σ caller).toNat)
    (ho : other ≠ caller) :
    balanceAfter other (callDispatcher 100 .none
      (txStateWith vaultCode σ caller ⟨0⟩ (calldataOf selWithdraw [n])))
      = some (balanceOf σ other) := by
  apply withdrawKeepsOtherSlots σ caller n _ h
  intro he
  have hA : AccountAddress.size = 2 ^ 160 := by decide
  have hz : (UInt256.ofNat 0).toNat < 1 := by decide
  have hlt160 : ∀ a : AccountAddress, a.val < 2 ^ 160 := fun a => hA ▸ a.isLt
  have hlt : ∀ a : AccountAddress, (UInt256.ofNat a.val).toNat < 2 ^ 160 := fun a => by
    have := hlt160 a
    rw [toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact this
  have := (hinj.1 _ _ _ _ hz hz (hlt other) (hlt caller) he).2
  have := hlt160 other; have := hlt160 caller
  rw [ofNat_eq_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at *
  exact ho (Fin.ext ‹other.val = caller.val›)

#assert_proved withdrawKeepsOtherBalances

/-- The collision-freedom hypothesis has a model, so the theorem above is not vacuous by its form. -/
example : ∃ f, SlotsInjective f 1 := slotsInjective_satisfiable 1 (by decide)

#assert_proved slotsInjective_satisfiable

/-! ## Control: the mutant -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- In `VaultBuggy`, withdrawing more than the balance succeeds and the balance wraps around to
`b + 2^256 - n`. -/
theorem mutantWithdrawTooMuchWraps (σ : Storage) (caller : AccountAddress) (n : Nat)
    (hn : n < 2 ^ 256) (h : (balanceOf σ caller).toNat < n) :
    balanceAfter caller (callDispatcher 100 .none
      (txStateWith vaultBuggyCode σ caller ⟨0⟩ (calldataOf selWithdraw [n])))
      = some (.ofNat ((balanceOf σ caller).toNat + 2 ^ 256 - n)) := by
  have hb : balanceOf σ caller = .ofNat (balanceOf σ caller).toNat := (ofNat_toNat _).symm
  generalize (balanceOf σ caller).toNat = b at hb h ⊢
  have hb256 : b % 2 ^ 256 = b := Nat.mod_eq_of_lt (by omega)
  have h256 : n % 2 ^ 256 = n := Nat.mod_eq_of_lt hn
  have hwrap : (b + (2 ^ 256 - n)) % 2 ^ 256 = b + 2 ^ 256 - n := by omega
  simp only [Nat.reducePow] at h256 hb256 hwrap ⊢
  simp only [balanceOf] at hb
  simp only [balanceAfter, slotAfter, storageAfter, callDispatcher, txStateWith, vaultBuggyCode,
    selWithdraw]
  vault_exec [h256, hb256, hb, hwrap]
  exact Account.getD_find?_updateStorage _ _ _

#assert_proved mutantWithdrawTooMuchWraps

end RatsolTest.Vault
