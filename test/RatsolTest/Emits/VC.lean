import RatsolTest.Emits.Code
import RatsolTest.Emits.Interface
import Ratsol.Axioms
import Ratsol.VC.Meets

/-!
# `emits` clauses by symbolic execution

`vc_meets` proves the events of each function of `Emits.sol` (`emits_meets`). Control: no function of
`EmitsBuggy.sol` but the getter is proved. `lake exe counterexampleReplays` replays a call for each.
-/

namespace RatsolTest.Emits

open Ratsol.Spec

def emitsSpec : String := include_str "Emits.spec"

def interface : Interface :=
  { contract := "Emits"
    vars := handWritten.vars
    selectors := handWritten.selectors
    unselected := []
    events := handWritten.events }

set_option maxHeartbeats 4000000 in
theorem emits_meets : Meets interface emitsCode emitsSpec := by vc_meets

#assert_proved emits_meets

/--
quiet(): when reverts_if does not hold, the call must end normally, return a value of type bool, emit exactly the events of emits and ensures must hold; 1 goal left open:
-/
#guard_msgs (substring := true) in
set_option maxHeartbeats 4000000 in
example : Meets interface emitsBuggyCode emitsSpec := by vc_meets

end RatsolTest.Emits
