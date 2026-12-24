import RatsolTest.Range.Spec
import Ratsol.VC.Meets
import Ratsol.Axioms

/-!
# Range example: the specification by symbolic execution

`rangeCode` meets `Range.spec` by `vc_meets` alone (`range_meets`), invariant included: every call
that does not revert keeps `low <= high`. The fields are packed, so the code reads and writes them
with masks and shifts, which `vc_simp` turns into arithmetic on the slot word
(`Ratsol.VC.andMask`); the specification's fields are read the same way. The `if`/`else` of
`include` is split into its three cases, and the `assert` after it is unreachable under the
invariant before the call. `setFrozen`'s check that its argument is a clean `bool` is decided from
`f < 2`, and `frozen()` returns 1 exactly when the stored byte is not 0.

Control: on `RangeBuggy`, which sets `high` whenever `low <= x`, `vc_meets` fails on `include`, on
the path where `x` is inside the range: the call sets `high` to `x` instead of keeping it.
-/

namespace RatsolTest.Range

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout Ratsol.Spec

set_option maxHeartbeats 4000000 in
/-- `rangeCode` meets `Range.spec`. -/
theorem range_meets : Meets interface rangeCode rangeSpec := by
  vc_meets

#assert_proved range_meets

/--
include(uint128): when reverts_if does not hold, the call must end normally and ensures and the invariant must hold; 1 goal left open:
-/
#guard_msgs (substring := true) in
set_option maxHeartbeats 4000000 in
example : Meets interface rangeBuggyCode rangeSpec := by
  vc_meets

end RatsolTest.Range
