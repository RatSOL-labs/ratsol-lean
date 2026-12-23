import RatsolTest.Diff.ControlFlow
import RatsolTest.Diff.Functions
import RatsolTest.Diff.Arithmetic
import RatsolTest.Diff.Data
import RatsolTest.Diff.Creation
import Ratsol.Solc.Artifacts

/-!
# Differential test: the EVMYulLean side

`lake exe yulDiff objects` prints the Yul objects of the creation cases, which
`difftest/compile_objects.py` compiles with `solc`. `lake exe yulDiff COMPILED`, given that
compiler output, runs every case on EVMYulLean's interpreter and prints one JSON array: for each
case, the Yul text or the bytecode, the transaction or the deployment, and the outcome. `difftest/`
replays the same programs and transactions on the EVM and compares.
-/

open RatsolTest.Diff Lean

def allCases : List DiffCase :=
  ControlFlow.cases ++ Functions.cases ++ Arithmetic.cases ++ Data.cases

/-- The creation and runtime bytecode `compile_objects.py` wrote for the case `name`. -/
def compiled (out : Json) (name : String) : Except String (ByteArray × ByteArray) := do
  let c ← out.getObjVal? name
  let hex (key : String) : Except String ByteArray := do
    match Ratsol.Solc.bytesOfHex? (← (← c.getObjVal? key).getStr?) with
    | some b => .ok b
    | none => .error s!"{name}: {key} is not hex"
  return (← hex "creation", ← hex "runtime")

def main (args : List String) : IO UInt32 := do
  let names := allCases.map (·.name) ++ Creation.cases.map (·.name)
  if names.eraseDups.length ≠ names.length then
    IO.eprintln "duplicate case names"
    return 1
  match args with
  | ["objects"] =>
    IO.println (Json.arr (Creation.cases.toArray.map (·.objectJson))).pretty
    return 0
  | [path] =>
    let out ← match Json.parse (← IO.FS.readFile path) with
      | .ok j => pure j
      | .error e => IO.eprintln s!"{path}: {e}"; return 1
    let mut deploys := #[]
    for c in Creation.cases do
      match compiled out c.name with
      | .ok (creation, runtime) => deploys := deploys.push (c.toJson creation runtime)
      | .error e => IO.eprintln e; return 1
    IO.println (Json.arr (allCases.toArray.map (·.toJson) ++ deploys)).pretty
    return 0
  | _ =>
    IO.eprintln "usage: yulDiff objects | yulDiff COMPILED_JSON"
    return 2
