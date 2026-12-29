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

-- calldata for `fallback`: no more than its first 4 bytes
#guard (unmatchedCalldata 0 5).data == #[] && (unmatchedCalldata 3 5).data == #[0, 0, 0]
#guard (unmatchedCalldata 4 0x12345678).data == #[0x12, 0x34, 0x56, 0x78]
#guard (unmatchedCalldata (2 ^ 255) 5).data == #[0, 0, 0, 5]

-- any other answer has no model
#guard answer "unsat\n(error \"cannot get value unless after a SAT or UNKNOWN response.\")\n" ==
  .ok none
#guard answer "unknown\n((v0 0))\n" == .ok none
#guard answer "" == .ok none

-- `sat` with values that do not parse is an error
#guard (answer "sat\n((v0 0)").toOption.isNone
#guard (answer "sat\n(v0 0)").toOption.isNone

/-- The query of OwnerBuggy's open goal (without its script). -/
def ownerQuery : Query := Query.mk "" "v0" "v1" [some "v2"] [(.slot 0, "v3")] [] [] [] none none none []

-- the model cvc5 gives for it: the owner is 1 and the caller 0
#guard
  let cx := counterexample ownerQuery [("v0", 0), ("v1", 0), ("v2", 0), ("v3", 1)]
  cx.caller.val == 0 && cx.value.toNat == 0 && cx.args == [0] && cx.witnesses == [] &&
    cx.storage.map (fun (p, w) => (p.key.toNat, w)) == [(0, 1)]

-- a constant the model does not give is 0, and so is an argument the goal does not mention
#guard
  let cx := counterexample (Query.mk "" "v0" none [none, some "v1"] [] ["v2"] [] [] none none none []) [("v0", 7)]
  cx.caller.val == 7 && cx.value.toNat == 0 && cx.args == [0, 0] && cx.witnesses == [0]

-- a mapping entry: its key is the value of the key's constant
#guard
  let cx := counterexample (Query.mk "" "v0" "v1" [] [(.entry 0 ["v2"], "v3")] [] [] [] none none none [])
    [("v2", 5), ("v3", 9)]
  match cx.storage with
  | [(.entry 0 5, 9)] => true
  | _ => false

-- the ghost variables as the model gives them, negative ones too, and 0 for one the goal does not
-- mention
#guard
  let cx := counterexample (Query.mk "" none none [] [] [] [some "v0", none, some "v1"] [] none none none [])
    [("v0", -3), ("v1", 4)]
  cx.ghosts == [-3, 0, 4]

/-- A query with one entry of the mapping at slot 0 read, for the key `v1`, and its sum `v3`. -/
def sumQuery : Query := Query.mk "" "v0" none [] [(.entry 0 ["v1"], "v2")] [] [] [(0, "v3")] none none none []

-- a sum of 5 over a read entry of 1: an entry of 4 for the largest address the call does not use
-- (the caller and the key are)
#guard
  let cx := counterexample sumQuery
    [("v0", 2 ^ 160 - 2), ("v1", 2 ^ 160 - 1), ("v2", 1), ("v3", 5)]
  cx.storage == [(.entry 0 (2 ^ 160 - 1), 1), (.entry 0 (2 ^ 160 - 3), 4)]

-- more than a word: full words, then the rest
#guard
  let cx := counterexample sumQuery [("v1", 1), ("v2", 0), ("v3", 2 ^ 257)]
  cx.storage == [(.entry 0 1, 0), (.entry 0 (2 ^ 160 - 1), 2 ^ 256 - 1),
    (.entry 0 (2 ^ 160 - 2), 2 ^ 256 - 1), (.entry 0 (2 ^ 160 - 3), 2)]

-- a key that is no address counts for no address: the entry adds nothing to the sum
#guard
  let cx := counterexample sumQuery [("v1", 2 ^ 160), ("v2", 1), ("v3", 1)]
  cx.storage == [(.entry 0 (2 ^ 160), 1), (.entry 0 (2 ^ 160 - 1), 1)]

-- a sum no larger than the entries read, or one that would take more than `fillerLimit` words:
-- nothing added
#guard
  let cx := counterexample sumQuery [("v1", 1), ("v2", 5), ("v3", 5)]
  cx.storage == [(.entry 0 1, 5)]
#guard
  let cx := counterexample sumQuery [("v1", 1), ("v2", 0), ("v3", 2 ^ 261)]
  cx.storage == [(.entry 0 1, 0)]

-- no key: the mapping's own slot (an entry of a mapping inside a mapping needs keccak256, which
-- runs compiled only: `lake exe counterexampleReplays` checks it)
#guard innerSlot 3 [] == 3

-- a slot of a struct in a mapping, for the value of its key
#guard
  let q := Query.mk "" none none [] [(.member 2 "v1" 1, "v2")] [] [] [] none none none []
  (counterexample q [("v1", 7), ("v2", 5)]).storage == [(.member 2 7 1, 5)]

end RatsolTest.Verify.Model
