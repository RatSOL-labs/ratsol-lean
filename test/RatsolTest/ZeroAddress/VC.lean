import RatsolTest.ZeroAddress.Code
import RatsolTest.ZeroAddress.Interface
import Ratsol.Axioms
import Ratsol.VC.Solver

/-!
# `address(0)` by symbolic execution

`vc_meets` proves `ZeroAddress.spec`, which has `address(0)` in an invariant, in `reverts_if`, `ensures` and
`emits`, and as a key of both kinds of mapping (`zeroAddress_meets`). It asks the solver, as `ratsol-core` does: in
`burn`, an entry at the caller and one at `address(0)` are the same if the caller is the zero address, which
`vc_omega` does not see. Control: `mint` of `ZeroAddressBuggy.sol`, which does not check its receiver, is
not proved.
-/

namespace RatsolTest.ZeroAddress

open Ratsol.Spec

def zeroAddressSpec : String := include_str "ZeroAddress.spec"

def interface : Interface :=
  { contract := "ZeroAddress"
    vars := handWritten.vars
    selectors := handWritten.selectors
    unselected := []
    events := handWritten.events }

set_option Elab.async false in
set_option ratsol.vc.solver true in
set_option maxHeartbeats 40000000 in
theorem zeroAddress_meets : Meets interface zeroAddressCode zeroAddressSpec := by vc_meets

#assert_proved zeroAddress_meets

/--
mint(address,uint256): when reverts_if holds, the call must revert; 1 goal left open:
-/
#guard_msgs (substring := true) in
set_option Elab.async false in
set_option maxHeartbeats 40000000 in
example : Meets interface zeroAddressBuggyCode zeroAddressSpec := by vc_meets

end RatsolTest.ZeroAddress
