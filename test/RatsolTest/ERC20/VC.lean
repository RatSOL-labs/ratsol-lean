import RatsolTest.ERC20.Code
import RatsolTest.ERC20.Interface
import Ratsol.Axioms
import Ratsol.VC.Meets

/-!
# ERC20 example: the specification by symbolic execution

`ERC20.spec` is a snapshot of `spec/ERC20.spec` in ratsol-examples. `erc20Code` meets it by `vc_meets`
alone (`erc20_meets`): `transfer` and `transferFrom` emit an event after they write the balances,
`transferFrom` lowers the caller's allowance unless it is `type(uint256).max`, no other entry of either
mapping changes, and each function emits exactly the event the standard asks for.

Control: `lake exe counterexampleReplays` replays a call for each mutant that breaks the
specification.
-/

namespace RatsolTest.ERC20

open Ratsol.Spec

/-- The specification, from `spec/ERC20.spec` in ratsol-examples. -/
def erc20Spec : String := include_str "ERC20.spec"

/-- What the specification is checked against: ERC20's name, state variables, selectors and events, which
`lake exe crossCheck` compares with `solc`'s output. -/
def interface : Interface :=
  { contract := "ERC20"
    vars := handWritten.vars
    selectors := handWritten.selectors
    unselected := []
    events := handWritten.events }

set_option maxHeartbeats 10000000 in
/-- `erc20Code` meets `ERC20.spec`. -/
theorem erc20_meets : Meets interface erc20Code erc20Spec := by vc_meets

#assert_proved erc20_meets

end RatsolTest.ERC20
