import RatsolTest.Allowance.Code
import RatsolTest.Allowance.Interface
import Ratsol.Axioms
import Ratsol.VC.Meets

/-!
# Entries of a mapping inside a mapping, by symbolic execution

`vc_meets` proves `Allowance.spec`, which reads `allowance[a][b]` with the caller, parameters, a state
variable and `forall` variables as keys: `approve` sets one allowance and keeps every other one and
every balance, and `transferFrom` lowers the allowance and moves the balance.

Control: `AllowanceBuggy`, whose `approve` and `transferFrom` are wrong, is not proved.
`lake exe counterexampleReplays` replays calls that break its specification.
-/

namespace RatsolTest.Allowance

open Ratsol.Spec

def allowanceSpec : String := include_str "Allowance.spec"

def interface : Interface :=
  { contract := "Allowance"
    vars := handWritten.vars
    selectors := handWritten.selectors
    unselected := [] }

set_option maxHeartbeats 40000000 in
theorem allowance_meets : Meets interface allowanceCode allowanceSpec := by vc_meets

#assert_proved allowance_meets

end RatsolTest.Allowance
