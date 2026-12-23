import RatsolTest.Vault.Withdraw
import Ratsol.Yul.Checked

/-!
# Vault example: `deposit`

`deposit()` is payable and adds `msg.value` to the caller's balance with checked arithmetic. Its Yul
reads the balance from the caller's slot, computes `sum := add(balance, callvalue())`, and panics if
`gt(balance, sum)`, the overflow check `solc` emits for `+` (`Ratsol.Yul.Checked`).

The theorems run `callDispatcher` on Vault's complete runtime Yul, with symbolic storage `σ`,
caller and `msg.value`, and fuel 100, as for `withdraw`.

- `depositCredits`: when the new balance fits in 256 bits, the call succeeds and the caller's
  balance becomes the old balance plus `msg.value`.
- `depositOverflowReverts`: when it does not fit, the call reverts with `Panic(0x11)` as revert
  data. `depositPanicBranch` checks that the branch taken is `solc`'s panic block with code
  `0x11`.
- `depositKeepsOtherSlots`: a successful deposit leaves every other storage slot as it was. No
  assumption about keccak256 is needed.
- `depositKeepsOtherBalances`: it leaves every other user's balance as it was, assuming
  `MappingSlotsInjective 1`, as for `withdraw`.

Control: `mutantDepositOverflowWraps` proves that in `VaultUncheckedDeposit` (the addition in an
`unchecked` block) an overflowing deposit succeeds and wraps the balance around, so
`depositOverflowReverts` depends on the check in the code.

Every theorem that runs the code is proved by symbolic execution alone (`vc_prove`);
`depositKeepsOtherBalances` follows from `depositKeepsOtherSlots`.
-/

namespace RatsolTest.Vault

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout

/-! ## A deposit that fits -/

/-- A deposit whose sum fits in 256 bits succeeds and adds `msg.value` to the caller's balance. -/
theorem depositCredits (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (h : (balanceOf σ caller).toNat + value.toNat < 2 ^ 256) :
    balanceAfter caller (callDispatcher 100 .none
      (txStateWith vaultCode σ caller value (calldataOf selDeposit [])))
      = some (.ofNat ((balanceOf σ caller).toNat + value.toNat)) := by
  vc_prove

#assert_proved depositCredits

/-- A deposit whose sum fits leaves every slot other than the caller's balance as it was. No
assumption about keccak256 is needed. -/
theorem depositKeepsOtherSlots (σ : Storage) (caller : AccountAddress) (value : UInt256) (k : UInt256)
    (h : (balanceOf σ caller).toNat + value.toNat < 2 ^ 256)
    (hk : k ≠ mappingSlot (.ofNat 0) (.ofNat caller.val)) :
    slotAfter k (callDispatcher 100 .none
      (txStateWith vaultCode σ caller value (calldataOf selDeposit [])))
      = some ((σ.find? k).getD (.ofNat 0)) := by
  vc_prove

#assert_proved depositKeepsOtherSlots

/-- A deposit whose sum fits leaves every other user's balance as it was, assuming keccak256 gives
different users different slots. -/
theorem depositKeepsOtherBalances (hinj : MappingSlotsInjective 1) (σ : Storage)
    (caller other : AccountAddress) (value : UInt256)
    (h : (balanceOf σ caller).toNat + value.toNat < 2 ^ 256) (ho : other ≠ caller) :
    balanceAfter other (callDispatcher 100 .none
      (txStateWith vaultCode σ caller value (calldataOf selDeposit [])))
      = some (balanceOf σ other) :=
  depositKeepsOtherSlots σ caller value _ h (hinj.addr_ne (by decide) ho)

#assert_proved depositKeepsOtherBalances

/-! ## A deposit that overflows -/

/-- A deposit whose sum does not fit in 256 bits reverts with `Panic(0x11)`. -/
theorem depositOverflowReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (h : 2 ^ 256 ≤ (balanceOf σ caller).toNat + value.toNat) :
    revertData (callDispatcher 100 .none
      (txStateWith vaultCode σ caller value (calldataOf selDeposit [])))
      = some (panicData panicOverflow) := by
  vc_prove

#assert_proved depositOverflowReverts

/-- The cases of the selector `switch` in a dispatcher of the shape `solc` emits:
`{ ... if gt(calldatasize(), 3) { switch ... } ... }`. -/
def selectorCases : Stmt → List (Ast.Literal × List Stmt)
  | .Block ss => ss.flatMap fun
      | .If _ [.Switch _ cases _] => cases
      | _ => []
  | _ => []

/-- The overflow check of `deposit`: the seventh statement of its case is `if gt(_3, sum)` with
`solc`'s panic block with code `0x11` as its body, the block whose revert data
`depositOverflowReverts` states. Checked by the kernel on the code read from `solc`'s output. -/
theorem depositPanicBranch :
    ((selectorCases vaultCode.dispatcher).find? (fun c => c.1 == UInt256.ofNat selDeposit)).map
        (fun c => c.2[6]?)
      = some (some (.If (.Call (.inl .GT) [.Var "_3", .Var "sum"]) (panicBlock panicOverflow))) := by
  kernel_rfl

#assert_proved depositPanicBranch
#assert_proved Ratsol.Abi.panic_H_return
#assert_proved Ratsol.Yul.exec_panicStores
#assert_proved Ratsol.Yul.exec_panicBlock

/-! ## Control: the mutant -/

/-- In `VaultUncheckedDeposit`, a deposit whose sum does not fit succeeds, and the balance wraps
around to `b + v - 2^256`. -/
theorem mutantDepositOverflowWraps (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (h : 2 ^ 256 ≤ (balanceOf σ caller).toNat + value.toNat) :
    balanceAfter caller (callDispatcher 100 .none
      (txStateWith vaultUncheckedDepositCode σ caller value (calldataOf selDeposit [])))
      = some (.ofNat ((balanceOf σ caller).toNat + value.toNat - 2 ^ 256)) := by
  vc_prove

#assert_proved mutantDepositOverflowWraps

end RatsolTest.Vault
