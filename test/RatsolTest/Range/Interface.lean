import Ratsol.Solc.CrossCheck
import Ratsol.VC.Unfold

/-!
# Range example: state variables and selectors

What the proofs take as given about the interface of `src/Range.sol` in ratsol-examples: its state
variables, in declaration order, and the selector of each function they call. `lake exe crossCheck`
compares both with `solc`'s output for the contract and its mutant (`Range.json`, `RangeBuggy.json`).
The packed fields the proofs use are the layout below (`fields_layout` in `Fields.lean`).
-/

namespace RatsolTest.Range

open Ratsol.Abi Ratsol.Layout Ratsol.Solc

@[vc_unfold] def selInclude : Nat := 0x84a63757
@[vc_unfold] def selSetFrozen : Nat := 0x7e932d32
@[vc_unfold] def selLow : Nat := 0xc40de79a
@[vc_unfold] def selHigh : Nat := 0x713658f3
@[vc_unfold] def selKeeper : Nat := 0xaced1661
@[vc_unfold] def selFrozen : Nat := 0x054f7d9c

/-- Range's state variables, in declaration order. -/
def stateVars : List Decl :=
  [⟨"low", .uint 128⟩, ⟨"high", .uint 128⟩, ⟨"keeper", .address⟩, ⟨"frozen", .bool⟩]

/-- The storage the proofs use: `low` and `high` share slot 0, `keeper` and `frozen` share slot 1. -/
theorem stateVars_layout :
    (layout stateVars).map (fun p => (p.name, p.slot, p.offset))
      = [("low", 0, 0), ("high", 0, 16), ("keeper", 1, 0), ("frozen", 1, 20)] := by decide

/-- The facts above, for `lake exe crossCheck`: the state variables, and each selector constant with
the signature it stands for. -/
def handWritten : Expected where
  vars := stateVars
  selectors := [
    ("include(uint128)", selInclude),
    ("setFrozen(bool)", selSetFrozen),
    ("low()", selLow),
    ("high()", selHigh),
    ("keeper()", selKeeper),
    ("frozen()", selFrozen)]

end RatsolTest.Range
