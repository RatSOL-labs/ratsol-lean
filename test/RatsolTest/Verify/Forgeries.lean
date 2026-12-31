import Ratsol.Verify.Run
import Ratsol.Verify.Recheck

/-!
# `lake exe recheckForgeries`

`lean` loads cvc5's native code to check a proof, so the `.olean` it writes may be anything. This
program writes forged ones for a small input and checks that `recheck` gives none of them `PROVED`,
each for the reason it was made for.

Most forgeries start from the file with the statements alone, changed in one place. Its theorems are
then given a proof that is no proof (`forgeProofs`), so that nothing but the forgery, or
`leanchecker`, is left to refuse the file.
-/

namespace RatsolTest.Verify.Forgeries

open Lean Ratsol.Verify

/-! `checkConstants` refuses an expression whose cached data its shape does not give. No safe Lean
code builds such an expression, so a forged `.olean` is the only source of one, and no test can hand
the check one; the honest files further down exercise the accepting side. These guards instead pin
the recomputation that the check compares against: `Facts.of e` must give what Lean cached in `e`,
and must give the ranges and flags expected for a few hand-built shapes. -/

section
open Recheck
-- the recomputed facts agree with Lean's own cached data on honest expressions
#guard Facts.of (.bvar 3) == Facts.cached (.bvar 3)
#guard Facts.of (.lam `x (.sort .zero) (.bvar 2) .default) == Facts.cached (.lam `x (.sort .zero) (.bvar 2) .default)
#guard Facts.of (.app (.bvar 1) (.bvar 4)) == Facts.cached (.app (.bvar 1) (.bvar 4))
-- a loose bound variable keeps its range through an application
#guard (Facts.of (.app (.bvar 1) (.bvar 4))).range == 5
-- a binder binds the body's outermost variable, so the range drops by one under it
#guard (Facts.of (.lam `x (.sort .zero) (.bvar 2) .default)).range == 2
#guard (Facts.of (.lam `x (.sort .zero) (.bvar 0) .default)).range == 0
-- metavariables in a level are seen
#guard levelHasMVar (.mvar ⟨`u⟩)
#guard !levelHasMVar (.succ .zero)
end

/-- `solc`'s output, as far as the statement reads it. -/
def output : String :=
  "{\"contracts\":{\"V.sol\":{\"V\":{\"evm\":{\"bytecode\":{\"object\":\"6001\"},\
    \"deployedBytecode\":{\"object\":\"6002\"}}}}}}"

def input : Prepared where
  source := "V.sol"
  name := "V"
  compiler := { version := "0.8.39+commit.ce47f2c8", viaIR := true, evmVersion := "cancun",
                optimizerEnabled := true, optimizerRuns := 200 }
  hashes := {}
  yul := "object \"V\" {}"
  spec := "spec V {}"
  iface := { contract := "V", vars := [⟨"owner", .address⟩], selectors := [], unselected := [] }
  functions := []
  invariant := true

/-- What the process that checked the proof reported: everything is proved. -/
def claimed : Result := { status := .proved, reason := none }

/-- The theorems of a file with the proof `True.intro`, whatever they state. -/
def forgeProofs (m : ModuleData) : ModuleData :=
  { m with constants := m.constants.map fun
      | .thmInfo t => .thmInfo { t with value := .const ``True.intro [] }
      | c => c }

/-- Also declares `Ratsol.Spec.Verified`, which the file imports. -/
def redeclare (m : ModuleData) : ModuleData :=
  let name := `Ratsol.Spec.Verified
  let c := ConstantInfo.axiomInfo
    { name, levelParams := [], type := .const ``True [], isUnsafe := false }
  { m with constNames := m.constNames.push name, constants := m.constants.push c }

/-- A forged file: how the source changes, how the `.olean` changes, and what the reason must say. -/
structure Forgery where
  what : String
  edit : List (String × String) := []
  change : ModuleData → ModuleData := forgeProofs
  /-- Write the file without the forged proofs next to it, as its private part. -/
  privatePart : Bool := false
  reason : String

def verified : String := s!"theorem contractVerified :\n    {theoremStatement} := sorry"

def deploys : String := s!"theorem contractDeploys :\n    {deploymentStatement []} := sorry"

def forgeries : List Forgery := [
  { what := "another theorem under the expected name"
    edit := [(verified, "theorem contractVerified : True := trivial")]
    reason := "RatsolVerify.contractVerified is not the expected one" },
  { what := "another theorem about the deployment"
    edit := [(deploys, "theorem contractDeploys : True := trivial")]
    reason := "RatsolVerify.contractDeploys is not the expected one" },
  { what := "no theorem about the deployment"
    edit := [(deploys, "")]
    reason := "it does not declare RatsolVerify.contractDeploys" },
  { what := "an axiom under the expected name"
    edit := [(verified, s!"axiom contractVerified : {theoremStatement}")]
    reason := "RatsolVerify.contractVerified is not a theorem" },
  { what := "an unsafe definition that calls itself"
    edit := [(verified, s!"unsafe def contractVerified : {theoremStatement} := contractVerified")]
    reason := "RatsolVerify.contractVerified is not a theorem" },
  { what := "a proof from a new axiom"
    edit := [(verified, s!"axiom hidden : {theoremStatement}\n\
      theorem contractVerified : {theoremStatement} := hidden")]
    change := id
    reason := "depends on the axiom RatsolVerify.hidden" },
  { what := "an unfinished proof"
    change := id
    reason := "depends on the axiom sorryAx" },
  { what := "another specification"
    edit := [(s!"include_str {specFile.quote}", "\"spec V { }\"")]
    reason := "RatsolVerify.contractSpec is not the expected one" },
  { what := "another interface"
    edit := [("name := \"owner\"", "name := \"other\"")]
    reason := "RatsolVerify.contractInterface is not the expected one" },
  { what := "other runtime code"
    edit := [("\"deployedBytecode\"", "\"bytecode\"")]
    reason := "RatsolVerify.contractRuntime is not the expected one" },
  { what := "another import"
    edit := [("import Ratsol.Axioms\n", "import Ratsol.Axioms\nimport Ratsol.Verify.Result\n")]
    reason := "it imports other modules" },
  { what := "a second declaration of what the statement uses"
    change := redeclare ∘ forgeProofs
    reason := "it declares Ratsol.Spec.Verified again" },
  { what := "a wrong proof of the expected theorem"
    reason := "leanchecker did not accept the proof" },
  { what := "a wrong proof, with another file for leanchecker to read"
    privatePart := true
    reason := "leanchecker did not accept the proof" }]

/-- Whether `recheck` refuses the forgery `f`, made in the empty directory `dir`, for its reason. -/
unsafe def refused (sysroot dir : System.FilePath) (f : Forgery) : IO Bool := do
  let mut text := statementSource input
  for (old, new) in f.edit do
    unless (text.splitOn old).length == 2 do throw <| .userError s!"{f.what}: not once in the file: {old}"
    text := text.replace old new
  IO.FS.writeFile (dir / yulFile) input.yul
  IO.FS.writeFile (dir / specFile) input.spec
  IO.FS.writeFile (dir / outputFile) output
  let source := dir / s!"{moduleName}.lean"
  IO.FS.writeFile source text
  let olean := dir / s!"{moduleName}.olean"
  let honest := dir / "honest.olean"
  let out ← IO.Process.output { cmd := (sysroot / "bin" / "lean").toString,
                                args := #[s!"--root={dir}", "-o", honest.toString, source.toString] }
  if out.exitCode != 0 then throw <| .userError s!"{f.what}: Lean failed:\n{out.stdout}{out.stderr}"
  let (m, _) ← readModuleData honest
  let forged := f.change m
  if f.privatePart then
    saveModuleDataParts `Verify #[(olean, forged), (olean.addExtension "server", forged),
      (olean.addExtension "private", m)]
  else saveModuleData olean `Verify forged
  let r ← recheck sysroot dir input output claimed
  let reason := r.reason.getD ""
  let ok := r.status == .unknown && (reason.splitOn f.reason).length == 2
  IO.println s!"{if ok then "ok" else "FAIL"}: {f.what}"
  unless ok do IO.println s!"  {r.status.name}: {reason}"
  return ok

unsafe def run : IO UInt32 := do
  let some sysroot ← IO.getEnv "LEAN_SYSROOT"
    | IO.eprintln "run this with `lake exe recheckForgeries`"; return 2
  let mut failures := 0
  for f in forgeries do
    unless ← IO.FS.withTempDir fun dir => refused sysroot dir f do failures := failures + 1
  IO.println s!"{forgeries.length - failures} of {forgeries.length} forgeries refused"
  return if failures == 0 then 0 else 1

end RatsolTest.Verify.Forgeries

/-- `recheck` runs its own executable for the comparison, as in `ratsol-core`. -/
unsafe def main (args : List String) : IO UInt32 :=
  match args with
  | "recheck" :: rest => Ratsol.Verify.Recheck.main rest
  | _ => RatsolTest.Verify.Forgeries.run
