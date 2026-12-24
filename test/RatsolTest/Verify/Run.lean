import Ratsol.Verify.Run
import Lean.Data.Json.Elab

/-!
# From Lean's messages to a status

`readMessages` and `interpret` on hand-written output of `lean --json`, run by `#guard`. Lean itself
is run on the generated file by `ratsol verify` in ratsol-cli's tests.
-/

namespace RatsolTest.Verify.Run

open Lean (Json)
open Ratsol.Verify

/-- A prepared input with two specified functions. -/
def prepared : Prepared where
  source := "src/Owner.sol"
  name := "Owner"
  compiler := { version := "0.8.39+commit.ce47f2c8", viaIR := true, evmVersion := "cancun",
                optimizerEnabled := true, optimizerRuns := 200 }
  hashes := {}
  yul := ""
  spec := ""
  iface := ⟨"Owner", [], []⟩
  functions := ["setOwner(address)", "owner()"]

/-- A line of `lean --json`. -/
def message (severity : String) (data : String) : String :=
  (Json.mkObj [("severity", severity), ("data", data), ("fileName", "Verify.lean")]).compress

def fnReport (sig status : String) : String :=
  message "information" (Json.mkObj [("ratsol", "function"), ("signature", sig),
    ("status", status), ("open", Json.arr #[]), ("error", Json.null)]).compress

def axioms (names : List String) : String :=
  message "information" (Json.mkObj [("ratsol", "axioms"), ("theorem", theoremName),
    ("axioms", Json.arr (names.map Json.str).toArray)]).compress

def standard : List String := ["propext", "Classical.choice", "Quot.sound"]

/-- Status and reason for Lean's exit code and output lines. -/
def outcome (code : UInt32) (lines : List String) (stderr := "") : String × Option String :=
  let r := interpret prepared (readMessages code ("\n".intercalate lines) stderr)
  (r.status.name, r.reason)

-- other information messages and lines that are not JSON are not reports
#guard (readMessages 0 ("\n".intercalate [message "information" "PROVED", "garbage",
    fnReport "f()" "proved", message "error" "boom", ""]) "  crashed \n").reports.length == 1
#guard (readMessages 0 ("\n".intercalate [message "error" "boom"]) "").errors == ["boom"]
#guard (readMessages 0 "garbage" "crashed\n").other == "garbage\ncrashed"

#guard outcome 0 [fnReport "setOwner(address)" "proved", fnReport "owner()" "proved",
    axioms standard] == ("PROVED", none)

-- no axiom at all is fine too
#guard outcome 0 [fnReport "setOwner(address)" "proved", fnReport "owner()" "proved",
    axioms []] == ("PROVED", none)

#guard outcome 1 [fnReport "setOwner(address)" "open", fnReport "owner()" "proved",
    message "error" "vc_meets: could not prove …", axioms (standard ++ ["sorryAx"])] ==
  ("UNKNOWN", some "1 of 2 functions not proved: setOwner(address)")

#guard outcome 1 [fnReport "setOwner(address)" "open", fnReport "owner()" "notTried",
    axioms ["sorryAx"]] ==
  ("UNKNOWN", some "2 of 2 functions not proved: setOwner(address), owner()")

-- the solver's reasons for the goals it did not close: one line each, first lines only, counted
def openReport (sig : String) (notes : List Json) : String :=
  message "information" (Json.mkObj [("ratsol", "function"), ("signature", sig),
    ("status", "open"), ("open", Json.arr #[Json.mkObj [("requirement", "r"),
      ("goals", Json.arr (notes.map fun _ => Json.str "g").toArray),
      ("solver", Json.arr notes.toArray)]]), ("error", Json.null)]).compress

#guard outcome 1 [openReport "setOwner(address)" ["the solver found a model", Json.null,
      "the kernel rejected the proof\n  term", "the solver found a model"],
    fnReport "owner()" "proved", axioms ["sorryAx"]] ==
  ("UNKNOWN", some "1 of 2 functions not proved: setOwner(address)\n\
    setOwner(address): the solver did not close 2 goals: the solver found a model\n\
    setOwner(address): the solver did not close 1 goal: the kernel rejected the proof")

-- every function proved, but an axiom outside the policy
#guard outcome 0 [fnReport "setOwner(address)" "proved", fnReport "owner()" "proved",
    axioms (standard ++ ["Lean.ofReduceBool"])] ==
  ("UNKNOWN", some "the proof depends on axioms outside the policy: [Lean.ofReduceBool]")

-- every function proved, but Lean failed or reported an error elsewhere
#guard outcome 1 [fnReport "setOwner(address)" "proved", fnReport "owner()" "proved",
    axioms standard, message "error" "boom"] ==
  ("UNKNOWN", some "Lean exited with code 1:\nboom")
#guard (outcome 0 [fnReport "setOwner(address)" "proved", fnReport "owner()" "proved",
    axioms standard, message "error" "boom"]).1 == "UNKNOWN"

-- every function proved, but the specification has an invariant: the deployment is not proved
#guard (interpret { prepared with invariant := true } (readMessages 0 ("\n".intercalate
    [fnReport "setOwner(address)" "proved", fnReport "owner()" "proved", axioms standard]) "")).reason
  == some "every function keeps the invariant, but that the deployment establishes it is not \
    proved: the constructor is not verified automatically yet"

-- Lean stopped before the proof
#guard outcome 1 [message "error" "unknown module prefix 'Ratsol'"] ==
  ("UNKNOWN", some "Lean did not report every function of the specification:\n\
    unknown module prefix 'Ratsol'")
#guard outcome 134 [] (stderr := "Stack overflow detected. Aborting.") ==
  ("UNKNOWN", some "Lean did not report every function of the specification:\n\
    Stack overflow detected. Aborting.")

-- every function proved, but no axioms reported
#guard (outcome 0 [fnReport "setOwner(address)" "proved", fnReport "owner()" "proved"]).2.map
  (·.startsWith "Lean did not report the axioms") == some true

-- the axioms of another theorem are not the theorem's
#guard (outcome 0 [fnReport "setOwner(address)" "proved", fnReport "owner()" "proved",
    message "information" (Json.mkObj [("ratsol", "axioms"), ("theorem", "Other.thm"),
      ("axioms", Json.arr #[])]).compress]).2.map
  (·.startsWith "Lean did not report the axioms") == some true

end RatsolTest.Verify.Run
