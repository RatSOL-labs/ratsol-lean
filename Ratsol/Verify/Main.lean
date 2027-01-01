import Ratsol.Verify.Run
import Ratsol.Verify.Recheck
import Ratsol.Verify.Skeleton

/-!
# `lake exe ratsol-core`

The Lean side of `ratsol verify` and `ratsol spec new`. `ratsol-cli` compiles the contract with `solc`
and runs, from ratsol-lean, one of two commands.

## `verify`

```
lake exe ratsol-core verify --solc-output <out.json> --contract <Name> --spec <file.spec>
  --work-dir <dir> --output <result.json> [--max-heartbeats <n>] [--cvc5 <path>]
  [--source-dir <dir>]
```

`<out.json>` is `solc`'s standard JSON output, as `solc` wrote it, with the AST and, for the
contract, `irOptimized`, `storageLayout`, `evm.methodIdentifiers`, `evm.bytecode.object`,
`evm.deployedBytecode.object` and `metadata`. `<dir>` must exist; the Lean file and the texts it
reads are written there. The result is written to `<result.json>` as JSON, in the form of
`schema/verify-result.v1.schema.json`.

`--max-heartbeats` is the limit for the proof by `vc_meets` and, if the specification has an
invariant, for the one by `vc_deployment` (Lean's `maxHeartbeats`, in thousands; 0 means no limit),
10000000 by default.

`--cvc5` is the `cvc5` executable to ask for counterexamples when the proof leaves goals open; the
queries are written to `<dir>` too. Without it, no counterexample is looked for. `ratsol-cli`
checks the solver's version; `ratsol-core` does not need to, since a counterexample is replayed
before it is reported.

`--source-dir` is the directory `solc` ran in. The names of the source files in `<out.json>` are
paths from there. The files are read only to give the lines of what an `UNSUPPORTED` contract uses;
without the option, or if a file cannot be read, the reason names the file alone.

## `spec-new`

```
lake exe ratsol-core spec-new --solc-output <out.json> --contract <Name> --output <result.json>
  [--source-dir <dir>]
```

Writes a skeleton specification for the contract (`Ratsol.Spec.Skeleton`), from the same output of
`solc`. `<result.json>` gets a JSON object: `text` is the skeleton, or `null` if there is none, and
then `status` (`ERROR` or `UNSUPPORTED`) and `reason` say why. Nothing is proved.

`verify` also runs `ratsol-core recheck` (`Ratsol.Verify.Recheck`), which is not meant to be called
from elsewhere.

Both commands exit with 0 when they wrote a result, whatever its status, and with 2 on a usage error.
-/

namespace Ratsol.Verify.Main

open Ratsol.Verify

def usage : String :=
  "usage: ratsol-core verify --solc-output <out.json> --contract <Name> --spec <file.spec> \
    --work-dir <dir> --output <result.json> [--max-heartbeats <n>] [--cvc5 <path>] \
    [--source-dir <dir>]\n       \
    ratsol-core spec-new --solc-output <out.json> --contract <Name> --output <result.json> \
    [--source-dir <dir>]"

/-- The value of each `--flag value` pair in `args`. -/
def flags : List String → Except String (List (String × String))
  | [] => .ok []
  | f :: v :: rest =>
    if f.startsWith "--" then return ((f.drop 2).toString, v) :: (← flags rest)
    else .error s!"unexpected argument {f}"
  | [f] => .error s!"{f} needs a value"

/-- The text of the file `path`, which holds `what`. -/
def readText (path what : String) : IO (Except String String) := do
  try
    let bytes ← IO.FS.readBinFile path
    match String.fromUTF8? bytes with
    | some s => return .ok s
    | none => return .error s!"{what} {path} is not UTF-8"
  catch e => return .error s!"cannot read {what} {path}: {e}"

/-- The texts of the source files that `solc`'s output `out` names, by name, from the directory `solc`
    ran in. A file that cannot be read is left out. -/
def readSources (out : String) : Option String → IO (List (String × ByteArray))
  | none => return []
  | some dir => do
    let names : List String := ((Lean.Json.parse out).toOption.map Ratsol.Solc.sourceNames).getD []
    names.filterMapM fun (name : String) => do
      try
        let text ← IO.FS.readBinFile (System.FilePath.mk dir / (name : System.FilePath))
        return some (name, text)
      catch _ => return none

def runVerify (get : String → Option String) : IO UInt32 := do
  let (some outPath, some name, some specPath, some workDir, some resultPath) :=
      (get "solc-output", get "contract", get "spec", get "work-dir", get "output")
    | IO.eprintln usage; return 2
  let maxHeartbeats ← match get "max-heartbeats" with
    | none => pure defaultMaxHeartbeats
    | some n => match n.toNat? with
      | some n => pure n
      | none => IO.eprintln s!"--max-heartbeats: not a number: {n}"; return 2
  let result ← match ← readText specPath "the specification", ← readText outPath "solc's output" with
    | .error e, _ => pure { status := .error, reason := some e : Result }
    | .ok spec, .error e => pure { initial spec with reason := some e }
    | .ok spec, .ok out =>
      verify out name spec { workDir, maxHeartbeats, solver := (get "cvc5").map ({ path := · }) }
        (← readSources out (get "source-dir"))
  IO.FS.writeFile resultPath (result.toJson.pretty ++ "\n")
  return 0

def runSpecNew (get : String → Option String) : IO UInt32 := do
  let (some outPath, some name, some resultPath) := (get "solc-output", get "contract", get "output")
    | IO.eprintln usage; return 2
  let result ← match ← readText outPath "solc's output" with
    | .error e => pure (.error { status := .error, reason := some e })
    | .ok out => pure (skeletonOf out name (← readSources out (get "source-dir")))
  IO.FS.writeFile resultPath ((skeletonJson result).pretty ++ "\n")
  return 0

/-- The commands, with the options each one knows. -/
def commands : List (String × List String × ((String → Option String) → IO UInt32)) := [
  ("verify", ["solc-output", "contract", "spec", "work-dir", "output", "max-heartbeats", "cvc5",
    "source-dir"], runVerify),
  ("spec-new", ["solc-output", "contract", "output", "source-dir"], runSpecNew)]

def run (args : List String) : IO UInt32 := do
  let command :: rest := args | IO.eprintln usage; return 2
  let some (known, go) := commands.lookup command
    | IO.eprintln s!"unknown command {command}\n{usage}"; return 2
  let .ok fs := flags rest | IO.eprintln usage; return 2
  if let some (k, _) := fs.find? (!known.contains ·.1) then
    IO.eprintln s!"unknown option --{k}\n{usage}"; return 2
  go fun k => fs.lookup k

end Ratsol.Verify.Main

unsafe def main (args : List String) : IO UInt32 :=
  match args with
  | "recheck" :: rest => Ratsol.Verify.Recheck.main rest
  | _ => Ratsol.Verify.Main.run args
