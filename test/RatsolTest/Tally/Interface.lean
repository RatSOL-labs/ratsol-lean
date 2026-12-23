import Ratsol.Solc.CrossCheck
import Ratsol.VC.Unfold

/-!
# Tally example: state variables and selectors

What the proofs take as given about the interface of `src/Tally.sol` in ratsol-examples: its state
variables, in declaration order, and the selector of each function they call. `lake exe crossCheck`
compares both with `solc`'s output for the contract and its mutant (`Tally.json`,
`TallyBuggy.json`).
-/

namespace RatsolTest.Tally

open Ratsol.Abi Ratsol.Layout Ratsol.Solc

@[vc_unfold] def selAdd : Nat := 0x1003e2d2
@[vc_unfold] def selCounts : Nat := 0x0568e65e
@[vc_unfold] def selTotal : Nat := 0x2ddbd13a
@[vc_unfold] def selCap : Nat := 0x355274ea

/-- Tally's state variables, in declaration order. -/
def stateVars : List Decl := [⟨"counts", .mapping .address (.uint 256)⟩, ⟨"total", .uint 256⟩,
  ⟨"cap", .uint 256⟩]

/-- The storage the proofs use: the mapping `counts` at slot 0, `total` in slot 1, `cap` in slot 2. -/
theorem stateVars_layout :
    (layout stateVars).map (fun p => (p.name, p.slot, p.offset))
      = [("counts", 0, 0), ("total", 1, 0), ("cap", 2, 0)] := by decide

/-- The facts above, for `lake exe crossCheck`: the state variables, and each selector constant with
the signature it stands for. -/
def handWritten : Expected where
  vars := stateVars
  selectors := [
    ("add(uint256)", selAdd),
    ("counts(address)", selCounts),
    ("total()", selTotal),
    ("cap()", selCap)]

end RatsolTest.Tally
