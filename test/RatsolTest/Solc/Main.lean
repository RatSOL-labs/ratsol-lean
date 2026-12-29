import Ratsol.Solc.CrossCheck
import Ratsol.Abi.Error
import Ratsol.Abi.Panic
import RatsolTest.Owner.Interface
import RatsolTest.Receiver.Interface
import RatsolTest.Vault.Interface
import RatsolTest.Tally.Interface
import RatsolTest.Token.Interface
import RatsolTest.Position.Interface
import RatsolTest.Range.Interface
import RatsolTest.Listing.Interface
import RatsolTest.ERC20.Interface

/-!
# `lake exe crossCheck`

For each example and mutant, reads the snapshot of `solc`'s standard JSON output (kept current by
`scripts/check_solc_json.py`) and prints one line per comparison:

- the storage layout and the selectors Lean computes from the AST, against `storageLayout` and
  `methodIdentifiers` (`Ratsol.Solc.check`);
- the state variables and selector constants the example's proofs use, from its `Interface.lean`,
  against the same output (`Ratsol.Solc.checkExpected`).

It also checks the selectors of `Error(string)` and `Panic(uint256)` that the library uses. Run from
the repository root; exits with 1 if anything differs or cannot be read.
-/

namespace RatsolTest.Solc.Main

open Ratsol.Abi Ratsol.Solc

/-- Snapshot, contract name, and what the proofs state about the contract. A mutant has the same
state variables and functions as its original, so the proofs use the same constants for both. -/
def cases : List (String × String × Expected) := [
  ("test/RatsolTest/Owner/Owner.json", "Owner", RatsolTest.Owner.handWritten),
  ("test/RatsolTest/Owner/OwnerBuggy.json", "OwnerBuggy", RatsolTest.Owner.handWritten),
  ("test/RatsolTest/Receiver/Receiver.json", "Receiver", RatsolTest.Receiver.handWritten),
  ("test/RatsolTest/Receiver/ReceiverBuggy.json", "ReceiverBuggy", RatsolTest.Receiver.handWritten),
  ("test/RatsolTest/Vault/Vault.json", "Vault", RatsolTest.Vault.handWritten),
  ("test/RatsolTest/Vault/VaultBuggy.json", "VaultBuggy", RatsolTest.Vault.handWritten),
  ("test/RatsolTest/Vault/VaultUncheckedDeposit.json", "VaultUncheckedDeposit",
    RatsolTest.Vault.handWritten),
  ("test/RatsolTest/Tally/Tally.json", "Tally", RatsolTest.Tally.handWritten),
  ("test/RatsolTest/Tally/TallyBuggy.json", "TallyBuggy", RatsolTest.Tally.handWritten),
  ("test/RatsolTest/Token/Token.json", "Token", RatsolTest.Token.handWritten),
  ("test/RatsolTest/Token/TokenBuggy.json", "TokenBuggy", RatsolTest.Token.handWritten),
  ("test/RatsolTest/Range/Range.json", "Range", RatsolTest.Range.handWritten),
  ("test/RatsolTest/Range/RangeBuggy.json", "RangeBuggy", RatsolTest.Range.handWritten),
  ("test/RatsolTest/Listing/Listing.json", "Listing", RatsolTest.Listing.handWritten),
  ("test/RatsolTest/Listing/ListingTruncatedPrice.json", "ListingTruncatedPrice",
    RatsolTest.Listing.handWritten),
  ("test/RatsolTest/Listing/ListingWrongTag.json", "ListingWrongTag", RatsolTest.Listing.handWritten),
  ("test/RatsolTest/Position/Position.json", "Position", RatsolTest.Position.handWritten),
  ("test/RatsolTest/Position/PositionBuggy.json", "PositionBuggy", RatsolTest.Position.handWritten),
  ("test/RatsolTest/ERC20/ERC20.json", "ERC20", RatsolTest.ERC20.handWritten),
  ("test/RatsolTest/ERC20/ERC20KeepsAllowance.json", "ERC20KeepsAllowance",
    RatsolTest.ERC20.handWritten),
  ("test/RatsolTest/ERC20/ERC20UncheckedAllowance.json", "ERC20UncheckedAllowance",
    RatsolTest.ERC20.handWritten),
  ("test/RatsolTest/ERC20/ERC20SilentTransferFrom.json", "ERC20SilentTransferFrom",
    RatsolTest.ERC20.handWritten)]

/-- The findings for one snapshot, which must hold exactly the contract `name`. -/
def checkSnapshot (path name : String) (e : Expected) : IO (List Finding) := do
  let text ← IO.FS.readFile path
  match readContracts text with
  | .error err => return [⟨false, s!"cannot read {path}: {err}"⟩]
  | .ok [c] =>
    if c.name == name then return check c ++ checkExpected c e
    else return [⟨false, s!"{path} holds contract {c.name}, expected {name}"⟩]
  | .ok cs => return [⟨false, s!"{path} holds {cs.length} contracts, expected only {name}"⟩]

/-- Selector constants of the library. -/
def libraryFindings : List Finding :=
  [("Error(string)", errorSelector), ("Panic(uint256)", panicSelector)].map fun (sig, n) =>
    ⟨selector sig == n, s!"library constant {selectorHex n} = selector {sig}"⟩

end RatsolTest.Solc.Main

open RatsolTest.Solc.Main in
def main : IO UInt32 := do
  let mut checks := 0
  let mut diffs := 0
  for (path, name, e) in cases do
    IO.println s!"== {path} ({name})"
    let fs ← try checkSnapshot path name e catch err => pure [⟨false, s!"cannot read {path}: {err}"⟩]
    for f in fs do
      IO.println f.render
    checks := checks + fs.length
    diffs := diffs + (fs.filter (!·.ok)).length
  IO.println "== library"
  for f in libraryFindings do
    IO.println f.render
  checks := checks + libraryFindings.length
  diffs := diffs + (libraryFindings.filter (!·.ok)).length
  IO.println s!"{checks - diffs}/{checks} checks agree"
  return if diffs == 0 then 0 else 1
