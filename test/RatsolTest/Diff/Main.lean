import RatsolTest.Diff.ControlFlow
import RatsolTest.Diff.Functions
import RatsolTest.Diff.Arithmetic
import RatsolTest.Diff.Data

/-!
# Differential test: the EVMYulLean side

`lake exe yulDiff` runs every case on EVMYulLean's interpreter and prints one JSON array: for each
case, the Yul text, the transaction, and the outcome. `difftest/` replays the same programs and
transactions on the EVM and compares.
-/

open RatsolTest.Diff

def allCases : List DiffCase :=
  ControlFlow.cases ++ Functions.cases ++ Arithmetic.cases ++ Data.cases

def main : IO UInt32 := do
  let names := allCases.map (·.name)
  if names.eraseDups.length ≠ names.length then
    IO.eprintln "duplicate case names"
    return 1
  IO.println (Lean.Json.arr (allCases.toArray.map (·.toJson))).pretty
  return 0
