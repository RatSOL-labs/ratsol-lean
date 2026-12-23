import Ratsol.Solc.CrossCheck
import Ratsol.VC.Unfold

/-!
# Owner example: state variables and selectors

What the proofs take as given about the interface of `src/Owner.sol` in ratsol-examples: its state
variables, in declaration order, and the selector of each function they call. `lake exe crossCheck`
compares both with `solc`'s output for the contract and its mutant (`Owner.json`,
`OwnerBuggy.json`).
-/

namespace RatsolTest.Owner

open Ratsol.Abi Ratsol.Layout Ratsol.Solc

@[vc_unfold] def selSetOwner : Nat := 0x13af4035
@[vc_unfold] def selOwner : Nat := 0x8da5cb5b

/-- Owner's state variables, in declaration order. -/
def stateVars : List Decl := [⟨"owner", .address⟩]

/-- The storage the proofs use: `owner` in slot 0. -/
theorem stateVars_layout :
    (layout stateVars).map (fun p => (p.name, p.slot, p.offset))
      = [("owner", 0, 0)] := by decide

/-- The facts above, for `lake exe crossCheck`: the state variables, and each selector constant with
the signature it stands for. -/
def handWritten : Expected where
  vars := stateVars
  selectors := [
    ("setOwner(address)", selSetOwner),
    ("owner()", selOwner)]

end RatsolTest.Owner
