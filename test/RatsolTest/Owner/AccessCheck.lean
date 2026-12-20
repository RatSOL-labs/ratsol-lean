import Ratsol
import RatsolTest.Owner.Code

/-!
# Owner example: the access check, with a symbolic caller

The fragment below is the access check on `setOwner`'s path in Owner's runtime Yul:

```yul
let _3 := sload(0)
if iszero(eq(caller(), and(_3, sub(shl(160, 1), 1)))) { revert(0, 0) }
sstore(0, 7)
```

`accessCheckReverts`: for every caller whose address differs from the stored owner (alice), the
fragment ends in `Revert`. Only the caller is symbolic; storage (owner = alice), calldata, value and
fuel are concrete.

Controls. Two controls prove the negation of what a vacuous or wrong proof would allow, so they show
that the main theorem depends on both the hypothesis and the check:
- `ownerPasses`: when the caller is the owner, the fragment does not revert, so the hypothesis
  "caller ≠ owner" is needed;
- `mutantNonOwnerPasses`: without the check, a caller other than the owner does not revert, so the
  check is what causes the revert.
-/

namespace RatsolTest.Owner

open EvmYul EvmYul.Yul EvmYul.Yul.Ast

/-! ## Helper lemmas -/

/-- RBMap lookup after inserting into an empty map, with a concrete key. The tree shape does not
depend on the stored value, so `rfl` works for any `acc`. -/
theorem find_account (acc : Account .Yul) :
    (Batteries.RBMap.insert (∅ : AccountMap .Yul) contractAddr acc).find? contractAddr = some acc := rfl

/-- Same for storage slot 0, with any stored value. -/
theorem find_slot0 (v : UInt256) :
    (Batteries.RBMap.insert (∅ : Storage) (UInt256.ofNat 0) v).find? (UInt256.ofNat 0) = some v := rfl

/-- The 160-bit address mask leaves alice unchanged. -/
theorem mask_alice :
    UInt256.land (UInt256.ofNat alice)
      ((flip UInt256.shiftLeft (UInt256.ofNat 160) (UInt256.ofNat 1)).sub (UInt256.ofNat 1))
      = UInt256.ofNat alice := by decide

/-- An address survives the round trip through `UInt256`. -/
theorem ofUInt256_val (a : AccountAddress) : AccountAddress.ofUInt256 (UInt256.ofNat a.val) = a := by
  have ha := a.isLt
  unfold AccountAddress.size at ha
  apply Fin.ext
  simp [AccountAddress.ofUInt256, UInt256.ofNat, Id.run, Fin.ofNat, AccountAddress.size, UInt256.size]

/-- For a caller other than alice, `iszero(eq(caller, alice))` is non-zero, so the revert branch runs. -/
theorem checkFires (a : AccountAddress) (h : a ≠ AccountAddress.ofUInt256 (UInt256.ofNat alice)) :
    ¬ (((UInt256.ofNat a.val).eq (UInt256.ofNat alice)).isZero = ⟨0⟩) := by
  have hne : UInt256.ofNat a.val ≠ UInt256.ofNat alice := by
    intro e; apply h; rw [← ofUInt256_val a, e]
  simp [UInt256.eq, UInt256.isZero, hne]
  decide

/-! ## The fragment and its mutant -/

def accessCheck : Stmt := <s {
    let _3 := sload(0)
    if iszero(eq(caller(), and(_3, sub(shl(160, 1), 1)))) { revert(0, 0) }
    sstore(0, 7)
  } >

def accessCheckMutant : Stmt := <s {
    let _3 := sload(0)
    sstore(0, 7)
  } >

/-- `true` iff execution ended in `Revert`. -/
def reverted : Except Exception State → Bool
  | .error .Revert => true
  | _ => false

/-! ## Main theorem -/

set_option maxRecDepth 100000 in
theorem accessCheckReverts (c : Nat)
    (hne : AccountAddress.ofUInt256 (.ofNat c) ≠ AccountAddress.ofUInt256 (.ofNat alice)) :
    reverted (exec 50 accessCheck .none (txState ownerCode alice c 0 ByteArray.empty)) = true := by
  simp only [reverted, accessCheck, txState, txStateWith]
  yul_exec
  simp [find_account, find_slot0, mask_alice, checkFires _ hne]

#assert_proved accessCheckReverts

/-! ## Controls -/

set_option maxRecDepth 100000 in
theorem ownerPasses :
    reverted (exec 50 accessCheck .none (txState ownerCode alice alice 0 ByteArray.empty)) = false := by
  simp only [reverted, accessCheck, txState, txStateWith]
  yul_exec
  simp [find_account, find_slot0, mask_alice]
  decide

#assert_proved ownerPasses

set_option maxRecDepth 100000 in
theorem mutantNonOwnerPasses (c : Nat) :
    reverted (exec 50 accessCheckMutant .none (txState ownerCode alice c 0 ByteArray.empty)) = false := by
  simp only [reverted, accessCheckMutant, txState, txStateWith]
  yul_exec

#assert_proved mutantNonOwnerPasses

end RatsolTest.Owner
