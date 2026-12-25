import RatsolTest.VC.Deployment
import Ratsol.VC.Solver

/-!
# `vc_deployment` with the solver imported

The Lean file `ratsol-core` writes imports `Ratsol.VC.Solver`, and with it Mathlib's simp lemmas.
`vc_deployment` runs without them, as `vc_meets` does (`VC/Solver.lean`), so it gives the same results
as in `VC/Deployment.lean`: a proof, and for a false invariant the goal left open. With those lemmas,
the false invariant below ends in a recursion error instead. As for `vc_meets`, the declaration must
not be elaborated in parallel with the file.
-/

namespace RatsolTest.VC.DeploymentSolver

open Ratsol.Spec
open RatsolTest.Spec.DeploymentEstablishes RatsolTest.VC.Deployment

set_option Elab.async false in
theorem mintsFixed_deploys_with_solver :
    DeploymentEstablishes ledgerIface [] mintsFixed creation runtime
      "spec C { invariant sum(m) == t; function f() { } }" := by
  vc_deployment

#assert_proved mintsFixed_deploys_with_solver

/--
a deployment that ends normally must leave the invariant true; 1 goal left open:
-/
#guard_msgs (substring := true) in
set_option Elab.async false in
example : DeploymentEstablishes ledgerIface [] mintsFixed creation runtime
    "spec C { invariant sum(m) == 2 * t; function f() { } }" := by
  vc_deployment

/--
error: vc_deployment: with lean-smt imported (Ratsol.VC.Solver), the proof must not be elaborated in parallel, so that its steps run without lean-smt's simp lemmas: put `set_option Elab.async false in` before the declaration
-/
#guard_msgs in
theorem storesFive_in_parallel :
    DeploymentEstablishes iface [] storesFive creation runtime text := by
  vc_deployment

end RatsolTest.VC.DeploymentSolver
