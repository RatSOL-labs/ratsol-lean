import Ratsol
import RatsolTest.Owner.Code

/-!
# Owner example: the access-check fragment

The fragment below is the access check on `setOwner`'s path in Owner's runtime Yul:

```yul
let _3 := sload(0)
if iszero(eq(caller(), and(_3, sub(shl(160, 1), 1)))) { revert(0, 0) }
sstore(0, 7)
```

This file defines the fragment, its mutant (the check removed) and shared helper lemmas, and proves
the mutant control `mutantNonOwnerPasses`: without the check, a caller other than the owner does not
revert, so the check is what causes the revert. The main theorems, with symbolic storage and caller,
are in `RatsolTest.Owner.AccessCheckAny`.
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

/-- An address survives the round trip through `UInt256`. -/
theorem ofUInt256_val (a : AccountAddress) : AccountAddress.ofUInt256 (UInt256.ofNat a.val) = a := by
  have ha := a.isLt
  unfold AccountAddress.size at ha
  apply Fin.ext
  simp [AccountAddress.ofUInt256, UInt256.ofNat, Id.run, Fin.ofNat, AccountAddress.size, UInt256.size]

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

/-! ## Control: the mutant -/

set_option maxRecDepth 100000 in
theorem mutantNonOwnerPasses (c : Nat) :
    reverted (exec 50 accessCheckMutant .none (txState ownerCode alice c 0 ByteArray.empty)) = false := by
  simp only [reverted, accessCheckMutant, txState, txStateWith]
  yul_exec

#assert_proved mutantNonOwnerPasses

end RatsolTest.Owner
