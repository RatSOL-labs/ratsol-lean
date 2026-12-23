import Lean

/-!
# Axiom policy

A result counts as `PROVED` only if the theorem depends on Lean's standard axioms and nothing else.
In particular `sorryAx` (an unfinished proof) and native evaluation (which trusts the Lean compiler
and linked C code) are rejected. `native_decide` and `bv_decide` record native evaluation as an
auxiliary axiom added for each use (`..._native.native_decide.ax_...`, `..._native.bv_decide.ax_...`);
older Lean versions used `Lean.ofReduceBool`. Since only the axioms below are allowed, all of these are
rejected.

`#assert_proved foo` fails elaboration, and therefore `lake build`, unless `foo` satisfies this policy.

`#report_axioms foo` only reports the axioms, as JSON, for a program that reads Lean's messages
(`lean --json`) and applies the policy itself.
-/

namespace Ratsol

open Lean Elab Command

/-- The only axioms a `PROVED` theorem may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `#assert_proved foo` checks that `foo` depends only on `Ratsol.allowedAxioms`. -/
elab "#assert_proved " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axioms ← liftCoreM <| collectAxioms name
  let disallowed := axioms.filter (fun a => !allowedAxioms.contains a)
  if disallowed.isEmpty then
    logInfo m!"{name}: PROVED (axioms: {axioms.toList})"
  else
    throwError m!"{name}: not PROVED, depends on disallowed axioms {disallowed.toList}"

/-- `#report_axioms foo` logs, as information, the JSON object
    `{"ratsol": "axioms", "theorem": "foo", "axioms": [...]}` with the axioms `foo` depends on. It
    does not check them against the policy. -/
elab "#report_axioms " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axioms ← liftCoreM <| collectAxioms name
  logInfo (Json.mkObj [("ratsol", "axioms"), ("theorem", toString name),
    ("axioms", toJson (axioms.toList.map toString))]).compress

end Ratsol
