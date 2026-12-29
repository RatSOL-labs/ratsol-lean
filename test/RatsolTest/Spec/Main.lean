import Ratsol.Spec.Statement
import RatsolTest.Owner.Interface
import RatsolTest.Vault.Interface
import RatsolTest.Tally.Interface
import RatsolTest.Token.Interface
import RatsolTest.Range.Interface
import RatsolTest.Listing.Interface
import RatsolTest.Position.Interface
import RatsolTest.ERC20.Interface

/-!
# `lake exe specCheck`

Reads the specification of each example, `<dir>/<Contract>.spec`, checks it against the contract's
interface (its name, state variables and selectors, which `lake exe crossCheck` compares with `solc`'s
output), and prints one line per file: whether it checks, the number of functions it specifies, and
its hash, the SHA-256 of its bytes computed in Lean (`Ratsol.Spec.specHash`).

`<dir>` is the first argument; without one, each example's snapshot under `test/RatsolTest` is read,
the file its `Spec.lean` proves the contract meets. `scripts/check_specs.py` runs this on both and
compares the hashes with Python's `hashlib`.

Exits non-zero if a file cannot be read or does not check.
-/

namespace RatsolTest.Spec.Main

open Ratsol.Spec

/-- Contract name and interface. -/
def cases : List (String × Ratsol.Solc.Expected) := [
  ("Owner", RatsolTest.Owner.handWritten),
  ("Vault", RatsolTest.Vault.handWritten),
  ("Tally", RatsolTest.Tally.handWritten),
  ("Token", RatsolTest.Token.handWritten),
  ("Range", RatsolTest.Range.handWritten),
  ("Listing", RatsolTest.Listing.handWritten),
  ("Position", RatsolTest.Position.handWritten),
  ("ERC20", RatsolTest.ERC20.handWritten)]

/-- The file of `name`'s specification: in `dir`, or its snapshot. -/
def path (dir : Option String) (name : String) : String :=
  match dir with
  | some d => s!"{d}/{name}.spec"
  | none => s!"test/RatsolTest/{name}/{name}.spec"

/-- The line for one file, and whether it checks. -/
def checkFile (file name : String) (e : Ratsol.Solc.Expected) : IO (Bool × String) := do
  let text ← IO.FS.readFile file
  let iface := { contract := name, vars := e.vars, selectors := e.selectors, unselected := [], events := e.events }
  match checkText iface text with
  | .ok c => return (true, s!"OK   {file} {c.contract}: {c.functions.length} functions, sha256 {specHash text}")
  | .error err => return (false, s!"FAIL {file}: {err}")

end RatsolTest.Spec.Main

open RatsolTest.Spec.Main in
def main (args : List String) : IO UInt32 := do
  let dir := args.head?
  let mut failed := 0
  for (name, e) in cases do
    let file := path dir name
    let (ok, line) ← try checkFile file name e catch err => pure (false, s!"FAIL {file}: cannot read: {err}")
    IO.println line
    if !ok then failed := failed + 1
  IO.println s!"{cases.length - failed}/{cases.length} specifications check"
  return if failed == 0 then 0 else 1
