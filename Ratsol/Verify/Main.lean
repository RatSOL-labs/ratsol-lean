import Ratsol.Verify.Run

/-!
# `lake exe ratsol-core`

The Lean side of `ratsol verify`. `ratsol-cli` compiles the contract with `solc` and runs, from
ratsol-lean:

```
lake exe ratsol-core verify --solc-output <out.json> --contract <Name> --spec <file.spec>
  --work-dir <dir> --output <result.json> [--max-heartbeats <n>] [--cvc5 <path>]
```

`<out.json>` is `solc`'s standard JSON output, as `solc` wrote it, with the AST and, for the
contract, `irOptimized`, `storageLayout`, `evm.methodIdentifiers`, `evm.bytecode.object`,
`evm.deployedBytecode.object` and `metadata`. `<dir>` must exist; the Lean file and the texts it
reads are written there. The result is written to `<result.json>` as JSON, in the form of
`schema/verify-result.v1.schema.json`.

`--max-heartbeats` is the limit for the proof by `vc_meets` (Lean's `maxHeartbeats`, in thousands;
0 means no limit), 4000000 by default.

`--cvc5` is the `cvc5` executable to ask for counterexamples when the proof leaves goals open; the
queries are written to `<dir>` too. Without it, no counterexample is looked for. `ratsol-cli`
checks the solver's version; `ratsol-core` does not need to, since a counterexample is replayed
before it is reported.

Exits with 0 when it wrote a result, whatever its status, and with 2 on a usage error.
-/

namespace Ratsol.Verify.Main

open Ratsol.Verify

def usage : String :=
  "usage: ratsol-core verify --solc-output <out.json> --contract <Name> --spec <file.spec> \
    --work-dir <dir> --output <result.json> [--max-heartbeats <n>] [--cvc5 <path>]"

/-- The value of each `--flag value` pair in `args`. -/
def flags : List String → Except String (List (String × String))
  | [] => .ok []
  | f :: v :: rest =>
    if f.startsWith "--" then return ((f.drop 2).toString, v) :: (← flags rest)
    else .error s!"unexpected argument {f}"
  | [f] => .error s!"{f} needs a value"

def run (args : List String) : IO UInt32 := do
  let .ok fs := match args with
      | "verify" :: rest => flags rest
      | _ => .error "the only command is verify"
    | IO.eprintln usage; return 2
  let get (k : String) : Option String := fs.lookup k
  let known :=
    ["solc-output", "contract", "spec", "work-dir", "output", "max-heartbeats", "cvc5"]
  if let some (k, _) := fs.find? (!known.contains ·.1) then
    IO.eprintln s!"unknown option --{k}\n{usage}"; return 2
  let (some outPath, some name, some specPath, some workDir, some resultPath) :=
      (get "solc-output", get "contract", get "spec", get "work-dir", get "output")
    | IO.eprintln usage; return 2
  let maxHeartbeats ← match get "max-heartbeats" with
    | none => pure 4000000
    | some n => match n.toNat? with
      | some n => pure n
      | none => IO.eprintln s!"--max-heartbeats: not a number: {n}"; return 2
  let readText (path : String) (what : String) : IO (Except String String) := do
    try
      let bytes ← IO.FS.readBinFile path
      match String.fromUTF8? bytes with
      | some s => return .ok s
      | none => return .error s!"{what} {path} is not UTF-8"
    catch e => return .error s!"cannot read {what} {path}: {e}"
  let result ← match ← readText specPath "the specification", ← readText outPath "solc's output" with
    | .error e, _ => pure { status := .error, reason := some e : Result }
    | .ok spec, .error e => pure { initial spec with reason := some e }
    | .ok spec, .ok out =>
      verify out name spec { workDir, maxHeartbeats, solver := (get "cvc5").map ({ path := · }) }
  IO.FS.writeFile resultPath (result.toJson.pretty ++ "\n")
  return 0

end Ratsol.Verify.Main

def main (args : List String) : IO UInt32 := Ratsol.Verify.Main.run args
