import Ratsol.Verify.Skeleton
import RatsolTest.Verify.Input

/-!
# What `skeletonOf` stops on

It stops where `prepare` does, with the same reason. A skeleton of a whole output is checked end to
end by `ratsol spec new` in ratsol-cli's tests.
-/

namespace RatsolTest.Verify.Skeleton

open Lean (Json)
open Ratsol.Verify RatsolTest.Verify.Input

def stopsWith (out : String) (name := "C") : Option (String × String) :=
  match skeletonOf out name with
  | .ok _ => none
  | .error r => some (r.status.name, r.reason.getD "")

#guard stopsWith (output (entry)) (name := "D") ==
  some ("ERROR", "solc's output has no contract named D (it has: a.sol:C)")
#guard stopsWith (output (entry (evm := "osaka"))) == Input.stopsWith (output (entry (evm := "osaka")))

#guard skeletonJson (.ok "spec C {}") ==
  json% {text: "spec C {}", status: null, reason: null}
#guard skeletonJson (skeletonOf (output (entry)) "D") == json% {text: null, status: "ERROR",
  reason: "solc's output has no contract named D (it has: a.sol:C)"}

end RatsolTest.Verify.Skeleton
