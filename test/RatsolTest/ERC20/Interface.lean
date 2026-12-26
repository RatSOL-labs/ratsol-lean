import Ratsol.Solc.CrossCheck

/-!
# ERC20 example: state variables and selectors

What the proof takes as given about the interface of `src/ERC20.sol` in ratsol-examples: its state
variables, in declaration order, and the selector of each function. `lake exe crossCheck` compares
both with `solc`'s output for the contract and its mutants (`ERC20.json`, `ERC20KeepsAllowance.json`,
`ERC20UncheckedAllowance.json`).
-/

namespace RatsolTest.ERC20

open Ratsol.Layout Ratsol.Solc

/-- The state variables and selectors of `ERC20` and its mutants. -/
def handWritten : Expected where
  vars := [⟨"balanceOf", .mapping .address (.uint 256)⟩,
    ⟨"allowance", .mapping .address (.mapping .address (.uint 256))⟩, ⟨"totalSupply", .uint 256⟩]
  selectors := [("approve(address,uint256)", 0x095ea7b3), ("transfer(address,uint256)", 0xa9059cbb),
    ("transferFrom(address,address,uint256)", 0x23b872dd), ("balanceOf(address)", 0x70a08231),
    ("allowance(address,address)", 0xdd62ed3e), ("totalSupply()", 0x18160ddd)]

end RatsolTest.ERC20
