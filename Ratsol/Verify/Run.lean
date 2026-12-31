import Ratsol.Axioms
import Ratsol.Verify.Source
import Ratsol.Verify.Disprove

/-!
# Running Lean on the generated file

`verify` prepares the input (`prepare`), writes the Lean file and the texts it reads into a
working directory, runs `lean --json` on it, and turns Lean's messages into the result.

Lean is the one of the toolchain `ratsol-core` was started with: `lake exe ratsol-core` sets
`LEAN_SYSROOT`, and `LEAN_PATH` so that the file can import Ratsol.

The file's proof may close goals with an SMT solver (`Ratsol.VC.Solver`), which calls cvc5's library
from lean-cvc5: `lean` loads it (`--load-dynlib`), and the solver's native code runs in the process
that also checks the proof. So `lean` writes the file's `.olean` too, and before a result is
`PROVED`, `recheck` checks that file in processes that do not load the library.

The result is `PROVED` only if all of these hold, and `UNKNOWN` otherwise:

- Lean exits with code 0 and reports no error;
- every function of the specification is reported proved, in the order written;
- `#report_axioms` reports the axioms of the theorem, by its name, and they are among
  `Ratsol.allowedAxioms`;
- if the specification has an invariant, the theorem that the deployment establishes it is reported
  proved, and its axioms, reported by its name too, are among `Ratsol.allowedAxioms`. The theorem
  about the functions only says that every call keeps the invariant;
- without the library, the file's `.olean` has these theorems, with the statements and the
  definitions that Lean gives them in a file without proofs, and they depend only on
  `Ratsol.allowedAxioms` (`Ratsol.Verify.Recheck`);
- `leanchecker` accepts the declarations of the same `.olean`.

When a function is not proved, the reason gives, for each goal left open that the solver was tried
on, why the solver did not close it: it found a model, it gave up, its proof could not be rebuilt in
full or the kernel rejected it, or the goal is not in its language.

When it is `UNKNOWN` and a solver is given, `disprove` looks for counterexamples to the functions
left open, and the result is `DISPROVED` if it finds one. It does not look for one to the statement
about the deployment.
-/

namespace Ratsol.Verify

open Lean (Json)

/-- What Lean said about the generated file. -/
structure LeanRun where
  exitCode : UInt32
  /-- The `ratsol` objects among the information messages, in order. -/
  reports : List Json
  /-- The text of the error messages, in order. -/
  errors : List String
  /-- What Lean printed that is not a message, such as a crash. -/
  other : String

/-- Sorts the lines `lean --json` printed into reports, errors and the rest. -/
def readMessages (exitCode : UInt32) (stdout stderr : String) : LeanRun := Id.run do
  let mut reports := []
  let mut errors := []
  let mut other := []
  for line in stdout.splitOn "\n" do
    if line.trimAscii.isEmpty then continue
    match Json.parse line with
    | .error _ => other := other ++ [line]
    | .ok msg =>
      let severity := (msg.getObjValAs? String "severity").toOption.getD ""
      let data := (msg.getObjValAs? String "data").toOption.getD ""
      if severity == "error" then
        errors := errors ++ [data]
      else if let .ok report := Json.parse data then
        if (report.getObjVal? "ratsol").isOk then reports := reports ++ [report]
  let rest := "\n".intercalate (other ++ [stderr]) |>.trimAscii |>.toString
  return { exitCode, reports, errors, other := rest }

/-- The reports of kind `kind`. -/
def LeanRun.ofKind (run : LeanRun) (kind : String) : List Json :=
  run.reports.filter fun j => (j.getObjValAs? String "ratsol").toOption == some kind

/-- At most `n` lines of `text`. -/
def firstLines (text : String) (n : Nat := 40) : String :=
  let lines := text.splitOn "\n"
  if lines.length ≤ n then text
  else "\n".intercalate (lines.take n) ++ s!"\n… ({lines.length - n} more lines)"

/-- Lean's errors and other output, for a reason. -/
def LeanRun.details (run : LeanRun) : String :=
  firstLines ("\n".intercalate ((run.errors ++ [run.other]).filter (!·.isEmpty)))

/-- Why the solver did not close the goals of `f` it was tried on, one line per distinct reason (its
    first line, without details such as the term the kernel rejected), with the number of goals;
    empty if it was not tried. -/
def solverNotes (f : FunctionResult) : List String :=
  let notes := f.opens.flatMap fun h => h.solver.filterMap (·.map fun n => (n.splitOn "\n").head!)
  let distinct := notes.foldl (init := []) fun acc n => if acc.contains n then acc else acc ++ [n]
  distinct.map fun n =>
    let k := (notes.filter (· == n)).length
    let goals := if k == 1 then "1 goal" else s!"{k} goals"
    s!"{f.signature}: the solver did not close {goals}: {n}"

/-- The axioms of theorem `name`, if Lean reported them. -/
def LeanRun.axioms? (run : LeanRun) (name : String) : Option (List String) :=
  (run.ofKind "axioms").findSome? fun j =>
    if (j.getObjValAs? String "theorem").toOption == some name then
      (j.getObjValAs? (List String) "axioms").toOption
    else none

/-- Why the axioms reported for `what` do not make it proved; `none` if they do. -/
def LeanRun.axiomsProblem (run : LeanRun) (what : String) : Option (List String) → Option String
  | none => some s!"Lean did not report the axioms of {what}:\n{run.details}"
  | some axioms =>
    let allowed := Ratsol.allowedAxioms.map toString
    match axioms.filter (!allowed.contains ·) with
    | [] => none
    | disallowed => some s!"the proof depends on axioms outside the policy: {disallowed}"

/-- The result of the proof about the deployment: `none` if the specification has no invariant, or
    Lean did not report on the proof. -/
def deploymentResult (p : Prepared) (run : LeanRun) : Option DeploymentResult :=
  if !p.invariant then none else
  match p.constructorParams with
  | .error e => some { status := "notTried", error := some e }
  | .ok params => do
    let d ← (run.ofKind "deployment").findSome? fun j => (DeploymentResult.fromJson? j).toOption
    return { d with theoremResult := (run.axioms? deploymentName).map fun axioms =>
      { name := deploymentName, statement := deploymentStatement params, axioms } }

/-- Why it is not proved that the deployment establishes the invariant, from its result; `none` if it
    is. -/
def deploymentProblem (run : LeanRun) : Option DeploymentResult → Option String
  | none => some s!"Lean did not report on it:\n{run.details}"
  | some d =>
    if let some e := d.error then
      some (firstLines ((e.dropPrefix "vc_deployment: ").toString))
    else if d.status != "proved" then
      let parts := d.opens.map fun h =>
        let goals := if h.goals.length == 1 then "1 goal" else s!"{h.goals.length} goals"
        s!"{h.requirement} ({goals} left open)"
      some ("; ".intercalate parts)
    else run.axiomsProblem "the theorem about the deployment" (d.theoremResult.map (·.axioms))

/-- The result for prepared input `p`, from what Lean said. -/
def interpret (p : Prepared) (run : LeanRun) : Result :=
  let base : Result :=
    { status := .unknown, reason := none, contract := some (p.source, p.name),
      compiler := some p.compiler, hashes := p.hashes }
  let functions := (run.ofKind "function").filterMap fun j => (FunctionResult.fromJson? j).toOption
  let axioms? := run.axioms? theoremName
  let theoremResult := axioms?.map fun axioms =>
    ({ name := theoremName, statement := theoremStatement, axioms } : TheoremResult)
  let deployment := deploymentResult p run
  let base := { base with functions, theoremResult, deployment }
  let unproved := functions.filter (·.status != "proved")
  let reason :=
    if !unproved.isEmpty then
      let names := ", ".intercalate (unproved.map (·.signature))
      let notes := unproved.flatMap solverNotes
      some s!"{unproved.length} of {p.functions.length} functions not proved: {names}\
        {String.join (notes.map ("\n" ++ ·))}"
    else if functions.map (·.signature) != p.functions then
      some s!"Lean did not report every function of the specification:\n\
        {run.details}"
    else if let some problem := run.axiomsProblem "the theorem" axioms? then some problem
    else if let some problem := if p.invariant then deploymentProblem run deployment else none then
      some s!"every function keeps the invariant, but that the deployment establishes it is not \
        proved: {problem}"
    else if run.exitCode != 0 || !run.errors.isEmpty then
      some s!"Lean exited with code {run.exitCode}:\n\
        {run.details}"
    else none
  match reason with
  | none => { base with status := .proved }
  | some r => { base with status := .unknown, reason := some r }

/-- The module name of the generated file, and of its `.olean`. -/
def moduleName : String := "Verify"

/-- The library of cvc5 that `Ratsol.VC.Solver` calls, which `lean` must load: built by Lake next to
    the `lib/lean` directory of the `cvc5` package, which is in `LEAN_PATH`. -/
def solverLibrary : IO (Option System.FilePath) := do
  let some path ← IO.getEnv "LEAN_PATH" | return none
  for dir in System.SearchPath.parse path do
    let some lib := dir.parent | continue
    for name in ["libcvc5_cvc5.dylib", "libcvc5_cvc5.so", "cvc5_cvc5.dll"] do
      if ← (lib / name).pathExists then return some (lib / name)
  return none

/-- The directory in the working directory for the files of `recheck`. -/
def recheckDir : String := "recheck"

/-- The module name of the file with the statements alone. -/
def statementModule : String := "Statement"

/-- `r`, a `PROVED` result for `p`, if the `.olean` in `workDir` proves the expected theorems, checked
    in processes that do not load the solver's library; `UNKNOWN` otherwise.

    What the first process left in `workDir` is not relied on: the texts are written again, to a new
    directory, and of the results only `Verify.olean` is copied there. `leanchecker` would also read
    `Verify.olean.server` and `Verify.olean.private`, and replay the declarations of the last one
    instead, which `compare` does not see. -/
def recheck (sysroot workDir : System.FilePath) (p : Prepared) (outText : String) (r : Result) :
    IO Result := do
  let refused (why : String) : Result :=
    { r with status := .unknown, reason := some s!"Lean reported a proof, but it was not accepted \
        when it was checked again without the solver's library: {why}" }
  let dir := workDir / recheckDir
  try
    IO.FS.createDir dir
    IO.FS.writeFile (dir / yulFile) p.yul
    IO.FS.writeFile (dir / specFile) p.spec
    if p.deploymentParams?.isSome then IO.FS.writeFile (dir / outputFile) outText
    let statement := dir / s!"{statementModule}.lean"
    IO.FS.writeFile statement (statementSource p)
    let proved := dir / s!"{moduleName}.olean"
    IO.FS.writeBinFile proved (← IO.FS.readBinFile (workDir / s!"{moduleName}.olean"))
    let expected := dir / s!"{statementModule}.olean"
    let run (what : String) (cmd : System.FilePath) (args : Array String)
        (env : Array (String × Option String) := #[]) : IO (Option Result) := do
      let out ← IO.Process.output { cmd := cmd.toString, args, env }
      if out.exitCode == 0 then return none
      return some <| refused s!"{what} (exit code {out.exitCode}):\n\
        {firstLines (out.stdout ++ out.stderr).trimAscii.toString}"
    if let some no ← run "Lean did not accept the statement alone" (sysroot / "bin" / "lean")
        #[s!"--root={dir}", "-o", expected.toString, statement.toString] then return no
    if let some no ← run "the file does not prove the expected theorem" (← IO.appPath)
        (#["recheck", proved.toString, expected.toString] ++ theoremNames p) then return no
    let path := System.SearchPath.parse ((← IO.getEnv "LEAN_PATH").getD "") ++ [dir]
    if let some no ← run "leanchecker did not accept the proof" (sysroot / "bin" / "leanchecker")
        #[moduleName] #[("LEAN_PATH", some (System.SearchPath.toString path))] then return no
    return r
  catch e => return refused s!"{e}"

/-- The heartbeat limit of a verification that sets none (Lean's `maxHeartbeats`, in thousands). -/
def defaultMaxHeartbeats : Nat := 10000000

/-- Options of a verification. -/
structure Options where
  /-- The directory to write the Lean file and the texts it reads into; it must exist. -/
  workDir : System.FilePath
  maxHeartbeats : Nat := defaultMaxHeartbeats
  /-- The solver to ask for counterexamples when the proof leaves goals open, if any. -/
  solver : Option Solver := none

/-- Verifies contract `name` of `solc`'s output `outText` against the specification `spec`. A
    failure to write the files or to run Lean is an `ERROR` result, with what was learned before.
    `texts` are the texts of the source files, by name, for the lines in reasons. -/
def verify (outText name spec : String) (o : Options) (texts : List (String × ByteArray) := []) :
    IO Result := do
  match prepare outText name spec texts with
  | .error r => return r
  | .ok p =>
    let failed (reason : String) : Result :=
      { status := .error, reason := some reason, contract := some (p.source, p.name),
        compiler := p.compiler, hashes := p.hashes }
    let some sysroot ← IO.getEnv "LEAN_SYSROOT"
      | return failed "LEAN_SYSROOT is not set: run ratsol-core with `lake exe ratsol-core` from \
          ratsol-lean, so that it finds Lean and the Ratsol library"
    let some solverLib ← solverLibrary
      | return failed "cvc5's library from lean-cvc5 (libcvc5_cvc5) is not next to any directory \
          of LEAN_PATH: build ratsol-lean with `lake build` and run ratsol-core with \
          `lake exe ratsol-core`"
    try
      if ← (o.workDir / recheckDir).pathExists then IO.FS.removeDirAll (o.workDir / recheckDir)
      IO.FS.writeFile (o.workDir / yulFile) p.yul
      IO.FS.writeFile (o.workDir / specFile) p.spec
      if p.deploymentParams?.isSome then IO.FS.writeFile (o.workDir / outputFile) outText
      let file := o.workDir / s!"{moduleName}.lean"
      IO.FS.writeFile file (source p o.maxHeartbeats)
      let lean := System.FilePath.mk sysroot / "bin" / "lean"
      let out ← IO.Process.output { cmd := lean.toString, args := #["--json",
        s!"--load-dynlib={solverLib}", s!"--root={o.workDir}", "-o",
        (o.workDir / s!"{moduleName}.olean").toString, file.toString] }
      let run := readMessages out.exitCode out.stdout out.stderr
      let r := interpret p run
      let r ← if r.status == .proved then
          recheck (System.FilePath.mk sysroot) o.workDir p outText r else pure r
      match o.solver, r.status with
      | some s, .unknown => disprove s o.workDir p (run.ofKind "function") r
      | _, _ => return r
    catch e =>
      return failed s!"cannot write the Lean file to {o.workDir} or run Lean on it: {e}"

end Ratsol.Verify
