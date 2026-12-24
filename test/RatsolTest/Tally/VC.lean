import RatsolTest.Tally.Spec
import Ratsol.VC.Meets
import Ratsol.Axioms

/-!
# Tally example: the specification by symbolic execution

`tallyCode` meets `Tally.spec` by `vc_meets` alone (`tally_meets`), invariant included: every call
that does not revert keeps the counts adding up to `total`. The calls of Tally's Yul functions
(`_min`, the checked additions) are executed like the rest of the code, the collision
freedom hypothesis (`hinj : MappingSlotsInjective 3`) separates the caller's count from `total`,
`cap` and the other counts, and the specification's `x < cap ? x : cap` is split into its two cases.

Control: on `TallyBuggy`, whose `_min` returns the larger value, `vc_meets` fails on `add`, on paths
of both cases of `x < cap ? x : cap`: the call adds the larger of `x` and `cap` instead of the
smaller.
-/

namespace RatsolTest.Tally

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout Ratsol.Spec

set_option maxHeartbeats 4000000 in
/-- `tallyCode` meets `Tally.spec`, given collision freedom for its slots. -/
theorem tally_meets : Meets interface tallyCode tallySpec := by
  vc_meets

#assert_proved tally_meets

/--
add(uint256): when reverts_if does not hold, the call must end normally and ensures and the invariant must hold; 6 goals left open:
-/
#guard_msgs (substring := true) in
set_option maxHeartbeats 4000000 in
example : Meets interface tallyBuggyCode tallySpec := by
  vc_meets

end RatsolTest.Tally
