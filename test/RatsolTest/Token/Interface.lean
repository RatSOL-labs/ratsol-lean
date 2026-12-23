import Ratsol.Solc.CrossCheck
import Ratsol.VC.Unfold

/-!
# Token example: state variables and selectors

What the proofs take as given about the interface of `src/Token.sol` in ratsol-examples: its state
variables, in declaration order, and the selector of each function they call. `lake exe crossCheck`
compares both with `solc`'s output for the contract and its mutant (`Token.json`,
`TokenBuggy.json`).
-/

namespace RatsolTest.Token

open Ratsol.Abi Ratsol.Layout Ratsol.Solc

@[vc_unfold] def selTransfer : Nat := 0xa9059cbb
@[vc_unfold] def selBalanceOf : Nat := 0x70a08231
@[vc_unfold] def selTotalSupply : Nat := 0x18160ddd

/-- Token's state variables, in declaration order. -/
def stateVars : List Decl := [⟨"balanceOf", .mapping .address (.uint 256)⟩, ⟨"totalSupply", .uint 256⟩]

/-- The storage the proofs use: the mapping `balanceOf` at slot 0, `totalSupply` in slot 1. -/
theorem stateVars_layout :
    (layout stateVars).map (fun p => (p.name, p.slot, p.offset))
      = [("balanceOf", 0, 0), ("totalSupply", 1, 0)] := by decide

/-- The facts above, for `lake exe crossCheck`: the state variables, and each selector constant with
the signature it stands for. -/
def handWritten : Expected where
  vars := stateVars
  selectors := [
    ("transfer(address,uint256)", selTransfer),
    ("balanceOf(address)", selBalanceOf),
    ("totalSupply()", selTotalSupply)]

end RatsolTest.Token
