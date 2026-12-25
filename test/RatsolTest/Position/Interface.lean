import Ratsol.Solc.CrossCheck
import Ratsol.VC.Unfold

/-!
# Position example: state variables and selectors

What the proofs take as given about the interface of `src/Position.sol` in ratsol-examples: its state
variables, in declaration order, and the selector of each function they call. `lake exe crossCheck`
compares both with `solc`'s output for the contract and its mutant (`Position.json`,
`PositionBuggy.json`).
-/

namespace RatsolTest.Position

open Ratsol.Abi Ratsol.Layout Ratsol.Solc

@[vc_unfold] def selSettle : Nat := 0x5d0f3959
@[vc_unfold] def selCharge : Nat := 0xa67c8e8e
@[vc_unfold] def selMoveTick : Nat := 0xc504815e
@[vc_unfold] def selShift : Nat := 0x0137ad09
@[vc_unfold] def selPnl : Nat := 0x3056f68b
@[vc_unfold] def selTick : Nat := 0x3eaf5d9f
@[vc_unfold] def selLower : Nat := 0xb951486d
@[vc_unfold] def selKeeper : Nat := 0xaced1661

/-- Position's state variables, in declaration order. -/
def stateVars : List Decl :=
  [⟨"pnl", .int 256⟩, ⟨"tick", .int 24⟩, ⟨"lower", .int 24⟩, ⟨"keeper", .address⟩]

/-- `pnl` fills slot 0; `tick`, `lower` and `keeper` share slot 1. -/
theorem stateVars_layout :
    (layout stateVars).map (fun p => (p.name, p.slot, p.offset))
      = [("pnl", 0, 0), ("tick", 1, 0), ("lower", 1, 3), ("keeper", 1, 6)] := by decide

/-- The facts above, for `lake exe crossCheck`: the state variables, and each selector constant with
the signature it stands for. -/
def handWritten : Expected where
  vars := stateVars
  selectors := [
    ("settle(int256)", selSettle),
    ("charge(int256)", selCharge),
    ("moveTick(int24)", selMoveTick),
    ("shift(int24)", selShift),
    ("pnl()", selPnl),
    ("tick()", selTick),
    ("lower()", selLower),
    ("keeper()", selKeeper)]

end RatsolTest.Position
