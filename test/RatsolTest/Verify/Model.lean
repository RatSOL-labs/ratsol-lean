import Ratsol.Verify.Model

/-!
# Reading a solver's answer

`answer` on what cvc5 prints, and `counterexample` on the values of a model, run by `#guard`.
-/

namespace RatsolTest.Verify.Model

open Ratsol.Verify Ratsol.VC.Smt

-- `sat` and the values, negative ones included; a value that is not an integer is skipped
#guard answer s!"sat\n((v0 0) (v1 (- 3)) (v2 {2 ^ 256 - 1}) (b true))\n" ==
  .ok (some [("v0", 0), ("v1", -3), ("v2", 2 ^ 256 - 1)])
#guard answer "sat\n()\n" == .ok (some [])

-- any other answer has no model
#guard answer "unsat\n(error \"cannot get value unless after a SAT or UNKNOWN response.\")\n" ==
  .ok none
#guard answer "unknown\n((v0 0))\n" == .ok none
#guard answer "" == .ok none

-- `sat` with values that do not parse is an error
#guard (answer "sat\n((v0 0)").toOption.isNone
#guard (answer "sat\n(v0 0)").toOption.isNone

/-- The query of OwnerBuggy's open goal (without its script). -/
def ownerQuery : Query := Query.mk "" "v0" "v1" [some "v2"] [(.slot 0, "v3")] [] [] []

-- the model cvc5 gives for it: the owner is 1 and the caller 0
#guard
  let cx := counterexample ownerQuery [("v0", 0), ("v1", 0), ("v2", 0), ("v3", 1)]
  cx.caller.val == 0 && cx.value.toNat == 0 && cx.args == [0] && cx.witnesses == [] &&
    cx.storage.map (fun (p, w) => (p.key.toNat, w)) == [(0, 1)]

-- a constant the model does not give is 0, and so is an argument the goal does not mention
#guard
  let cx := counterexample (Query.mk "" "v0" none [none, some "v1"] [] ["v2"] [] []) [("v0", 7)]
  cx.caller.val == 7 && cx.value.toNat == 0 && cx.args == [0, 0] && cx.witnesses == [0]

-- a mapping entry: its key is the value of the key's constant
#guard
  let cx := counterexample (Query.mk "" "v0" "v1" [] [(.entry 0 ["v2"], "v3")] [] [] [])
    [("v2", 5), ("v3", 9)]
  match cx.storage with
  | [(.entry 0 5, 9)] => true
  | _ => false

-- no key: the mapping's own slot (an entry of a mapping inside a mapping needs keccak256, which
-- runs compiled only: `lake exe counterexampleReplays` checks it)
#guard innerSlot 3 [] == 3

end RatsolTest.Verify.Model
