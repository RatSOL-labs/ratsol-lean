import Ratsol.Solc.CrossCheck

/-!
# ERC20 example: state variables, selectors and events

What the proof takes as given about the interface of `src/ERC20.sol` in ratsol-examples: its state
variables, in declaration order, the selector of each function, and its events. `lake exe crossCheck`
compares them with `solc`'s output for the contract and its mutants (`ERC20.json`,
`ERC20KeepsAllowance.json`, `ERC20UncheckedAllowance.json`, `ERC20SilentTransferFrom.json`).
-/

namespace RatsolTest.ERC20

open Ratsol.Layout Ratsol.Solc

/-- The state variables, selectors and events of `ERC20` and its mutants. -/
def handWritten : Expected where
  vars := [⟨"balanceOf", .mapping .address (.uint 256)⟩,
    ⟨"allowance", .mapping .address (.mapping .address (.uint 256))⟩, ⟨"totalSupply", .uint 256⟩]
  selectors := [("approve(address,uint256)", 0x095ea7b3), ("transfer(address,uint256)", 0xa9059cbb),
    ("transferFrom(address,address,uint256)", 0x23b872dd), ("balanceOf(address)", 0x70a08231),
    ("allowance(address,address)", 0xdd62ed3e), ("totalSupply()", 0x18160ddd)]
  events := [
    ⟨"Transfer", [⟨some .address, true⟩, ⟨some .address, true⟩, ⟨some (.uint 256), false⟩], false,
      0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef⟩,
    ⟨"Approval", [⟨some .address, true⟩, ⟨some .address, true⟩, ⟨some (.uint 256), false⟩], false,
      0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925⟩]

end RatsolTest.ERC20
