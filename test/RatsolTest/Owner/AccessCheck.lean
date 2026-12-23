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

This file defines the fragment, its mutant (the check removed) and a lemma about concrete storage,
and proves (`vc_prove`) the mutant control `mutantNonOwnerPasses`: without the check, a caller other
than the owner does not revert, so the check is what causes the revert. The main theorems, with
symbolic storage and caller, are in `RatsolTest.Owner.AccessCheckAny`.
-/

namespace RatsolTest.Owner

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Yul

/-! ## Concrete storage -/

/-- RBMap lookup after inserting slot 0 into empty storage, with any stored value. The tree shape does
not depend on the value, so `rfl` works. -/
theorem find_slot0 (v : UInt256) :
    (RBTree.RBMap.insert (∅ : Storage) (UInt256.ofNat 0) v).find? (UInt256.ofNat 0) = some v := rfl

/-! ## The fragment and its mutant -/

@[vc_unfold] def accessCheck : Stmt := <s {
    let _3 := sload(0)
    if iszero(eq(caller(), and(_3, sub(shl(160, 1), 1)))) { revert(0, 0) }
    sstore(0, 7)
  } >

@[vc_unfold] def accessCheckMutant : Stmt := <s {
    let _3 := sload(0)
    sstore(0, 7)
  } >

/-- `true` iff execution ended in `Revert`. -/
@[vc_unfold] def reverted : Except Exception State → Bool
  | .error (.Revert _) => true
  | _ => false

/-! ## Control: the mutant -/

theorem mutantNonOwnerPasses (c : Nat) :
    reverted (exec 50 accessCheckMutant .none (txState ownerCode alice c 0 ByteArray.empty)) = false := by
  vc_prove

#assert_proved mutantNonOwnerPasses

end RatsolTest.Owner
