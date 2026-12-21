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
  data. `depositPanicBranch` checks that the branch taken is `solc`'s panic block with code `0x11`.
- `depositKeepsOtherSlots`: a successful deposit leaves every other storage slot as it was. No
  assumption about keccak256 is needed.
- `depositKeepsOtherBalances`: it leaves every other user's balance as it was, assuming
  `MappingSlotsInjective 1`, as for `withdraw`.

Control: `mutantDepositOverflowWraps` proves that in `VaultUncheckedDeposit` (the addition in an
`unchecked` block) an overflowing deposit succeeds and wraps the balance around, so
`depositOverflowReverts` depends on the check in the code.
-/

namespace RatsolTest.Vault

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout

/-! ## A deposit that fits -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- A deposit whose sum fits in 256 bits succeeds and adds `msg.value` to the caller's balance. -/
theorem depositCredits (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (h : (balanceOf σ caller).toNat + value.toNat < 2 ^ 256) :
    balanceAfter caller (callDispatcher 100 .none
      (txStateWith vaultCode σ caller value (calldataOf selDeposit [])))
      = some (.ofNat ((balanceOf σ caller).toNat + value.toNat)) := by
  have hb : balanceOf σ caller = .ofNat (balanceOf σ caller).toNat := (ofNat_toNat _).symm
  have hv : value = .ofNat value.toNat := (ofNat_toNat _).symm
  have hblt : (balanceOf σ caller).toNat < 2 ^ 256 := (balanceOf σ caller).val.isLt
  have hvlt : value.toNat < 2 ^ 256 := value.val.isLt
  generalize (balanceOf σ caller).toNat = b at hb h hblt ⊢
  generalize value.toNat = v at hv h hvlt ⊢
  subst hv
  have hb256 : b % 2 ^ 256 = b := Nat.mod_eq_of_lt hblt
  have hv256 : v % 2 ^ 256 = v := Nat.mod_eq_of_lt hvlt
  have hsum : (b + v) % 2 ^ 256 = b + v := Nat.mod_eq_of_lt h
  have hov := add_overflow_eq_false b v hblt hvlt h
  simp only [Nat.reducePow] at hb256 hv256 hsum hov
  simp only [balanceOf] at hb
  simp only [balanceAfter, slotAfter, storageAfter, callDispatcher, txStateWith, vaultCode, selDeposit]
  mapping_exec [hb256, hv256, hb, hsum, hov]
  exact Account.getD_find?_updateStorage _ _ _

#assert_proved depositCredits

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- A deposit whose sum fits leaves every slot other than the caller's balance as it was. No
assumption about keccak256 is needed. -/
theorem depositKeepsOtherSlots (σ : Storage) (caller : AccountAddress) (value : UInt256) (k : UInt256)
    (h : (balanceOf σ caller).toNat + value.toNat < 2 ^ 256)
    (hk : k ≠ mappingSlot (.ofNat 0) (.ofNat caller.val)) :
    slotAfter k (callDispatcher 100 .none
      (txStateWith vaultCode σ caller value (calldataOf selDeposit [])))
      = some ((σ.find? k).getD (.ofNat 0)) := by
  have hb : balanceOf σ caller = .ofNat (balanceOf σ caller).toNat := (ofNat_toNat _).symm
  have hv : value = .ofNat value.toNat := (ofNat_toNat _).symm
  have hblt : (balanceOf σ caller).toNat < 2 ^ 256 := (balanceOf σ caller).val.isLt
  have hvlt : value.toNat < 2 ^ 256 := value.val.isLt
  generalize (balanceOf σ caller).toNat = b at hb h hblt
  generalize value.toNat = v at hv h hvlt
  subst hv
  have hb256 : b % 2 ^ 256 = b := Nat.mod_eq_of_lt hblt
  have hv256 : v % 2 ^ 256 = v := Nat.mod_eq_of_lt hvlt
  have hsum : (b + v) % 2 ^ 256 = b + v := Nat.mod_eq_of_lt h
  have hov := add_overflow_eq_false b v hblt hvlt h
  simp only [Nat.reducePow] at hb256 hv256 hsum hov
  simp only [balanceOf] at hb
  simp only [slotAfter, storageAfter, callDispatcher, txStateWith, vaultCode, selDeposit]
  mapping_exec [hb256, hv256, hb, hsum, hov]
  rw [Account.find?_updateStorage_of_ne _ _ hk]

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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- A deposit whose sum does not fit in 256 bits reverts with `Panic(0x11)`. -/
theorem depositOverflowReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (h : 2 ^ 256 ≤ (balanceOf σ caller).toNat + value.toNat) :
    revertData (callDispatcher 100 .none
      (txStateWith vaultCode σ caller value (calldataOf selDeposit [])))
      = some (panicData panicOverflow) := by
  have hb : balanceOf σ caller = .ofNat (balanceOf σ caller).toNat := (ofNat_toNat _).symm
  have hv : value = .ofNat value.toNat := (ofNat_toNat _).symm
  have hblt : (balanceOf σ caller).toNat < 2 ^ 256 := (balanceOf σ caller).val.isLt
  have hvlt : value.toNat < 2 ^ 256 := value.val.isLt
  generalize (balanceOf σ caller).toNat = b at hb h hblt
  generalize value.toNat = v at hv h hvlt
  subst hv
  have hb256 : b % 2 ^ 256 = b := Nat.mod_eq_of_lt hblt
  have hv256 : v % 2 ^ 256 = v := Nat.mod_eq_of_lt hvlt
  have hov := add_overflow_eq_true b v hblt hvlt h
  simp only [Nat.reducePow] at hb256 hv256 hov
  simp only [balanceOf] at hb
  simp only [revertData, callDispatcher, txStateWith, vaultCode, selDeposit]
  mapping_exec [hb256, hv256, hb, hov]
  -- The selector word `shl(224, 0x4e487b71)`, as `yul_exec` leaves it.
  rw [show (35408467139433450592217433187231851964531694900788300625387963629091585785856 : Nat)
      = panicSelector * 2 ^ 224 from rfl]
  exact panic_H_return _ panicOverflow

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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- In `VaultUncheckedDeposit`, a deposit whose sum does not fit succeeds, and the balance wraps
around to `b + v - 2^256`. -/
theorem mutantDepositOverflowWraps (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (h : 2 ^ 256 ≤ (balanceOf σ caller).toNat + value.toNat) :
    balanceAfter caller (callDispatcher 100 .none
      (txStateWith vaultUncheckedDepositCode σ caller value (calldataOf selDeposit [])))
      = some (.ofNat ((balanceOf σ caller).toNat + value.toNat - 2 ^ 256)) := by
  have hb : balanceOf σ caller = .ofNat (balanceOf σ caller).toNat := (ofNat_toNat _).symm
  have hv : value = .ofNat value.toNat := (ofNat_toNat _).symm
  have hblt : (balanceOf σ caller).toNat < 2 ^ 256 := (balanceOf σ caller).val.isLt
  have hvlt : value.toNat < 2 ^ 256 := value.val.isLt
  generalize (balanceOf σ caller).toNat = b at hb h hblt ⊢
  generalize value.toNat = v at hv h hvlt ⊢
  subst hv
  have hb256 : b % 2 ^ 256 = b := Nat.mod_eq_of_lt hblt
  have hv256 : v % 2 ^ 256 = v := Nat.mod_eq_of_lt hvlt
  have hwrap : (b + v) % 2 ^ 256 = b + v - 2 ^ 256 := by omega
  simp only [Nat.reducePow] at hb256 hv256 hwrap ⊢
  simp only [balanceOf] at hb
  simp only [balanceAfter, slotAfter, storageAfter, callDispatcher, txStateWith,
    vaultUncheckedDepositCode, selDeposit]
  mapping_exec [hb256, hv256, hb, hwrap]
  exact Account.getD_find?_updateStorage _ _ _

#assert_proved mutantDepositOverflowWraps

end RatsolTest.Vault
