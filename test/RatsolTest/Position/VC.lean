import RatsolTest.Position.Code
import Ratsol.VC.Meets
import Ratsol.Axioms

/-!
# Position example: the specification by symbolic execution

`Position.spec` is a snapshot of `spec/Position.spec` in ratsol-examples. `positionCode` meets it by
`vc_meets` alone (`position_meets`): the profit or loss and the ticks are read as the integers they stand
for, and `settle`, `charge` and `shift` revert exactly when the sum or difference is not an `int256`
or an `int24`. The hypothesis on keccak256 is absent, because Position has no mapping.

Control: on `PositionBuggy`, whose `settle` ignores a loss, `vc_meets` proves the other functions and
leaves `settle` open, on the path where `delta` is not positive.
-/

namespace RatsolTest.Position

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Spec

/-- The specification, from `spec/Position.spec` in ratsol-examples. -/
def positionSpec : String := include_str "Position.spec"

/-- What the specification is checked against: Position's name, state variables and selectors, which
`lake exe crossCheck` compares with `solc`'s output. -/
def interface : Interface :=
  { contract := "Position"
    vars := handWritten.vars
    selectors := handWritten.selectors
    unselected := [] }

set_option maxHeartbeats 4000000 in
/-- `positionCode` meets `Position.spec`. -/
theorem position_meets : Meets interface positionCode positionSpec := by
  vc_meets

#assert_proved position_meets

/--
settle(int256): when reverts_if does not hold, the call must end normally and ensures must hold;
-/
#guard_msgs (substring := true) in
set_option maxHeartbeats 4000000 in
example : Meets interface positionBuggyCode positionSpec := by
  vc_meets

end RatsolTest.Position
