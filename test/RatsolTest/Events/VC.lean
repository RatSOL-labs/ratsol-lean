import RatsolTest.Events.Code
import RatsolTest.Events.Interface
import Ratsol.Axioms
import Ratsol.VC.Meets

/-!
# Events by symbolic execution

`vc_meets` proves `Events.spec`, the whole behaviour of `Events.sol` with the events of each function
(`events_meets`): what they append to the log changes neither the storage, nor the returned bytes, nor
when a call reverts.

Control: `EventsBuggy`, whose `transfer` overwrites the receiver's balance, is not proved.
`lake exe counterexampleReplays` replays a call that breaks its specification.
-/

namespace RatsolTest.Events

open Ratsol.Spec

def eventsSpec : String := include_str "Events.spec"

def interface : Interface :=
  { contract := "Events"
    vars := handWritten.vars
    selectors := handWritten.selectors
    unselected := []
    events := handWritten.events }

set_option maxHeartbeats 4000000 in
theorem events_meets : Meets interface eventsCode eventsSpec := by vc_meets

#assert_proved events_meets

/--
transfer(address,uint256): when reverts_if does not hold, the call must end normally, return a value of type bool, emit exactly the events of emits and ensures and the invariant must hold;
-/
#guard_msgs (substring := true) in
set_option maxHeartbeats 4000000 in
example : Meets interface eventsBuggyCode eventsSpec := by vc_meets

end RatsolTest.Events
