import Ratsol.Solc.CrossCheck

/-!
# Contracts that compare addresses with `address(0)`: state variables, selectors and events
-/

namespace RatsolTest.ZeroAddress

open Ratsol.Layout Ratsol.Solc

/-- The state variables, selectors and events of `ZeroAddress.sol` and `ZeroAddressBuggy.sol`. -/
def handWritten : Expected where
  vars := [⟨"owner", .address⟩, ⟨"balanceOf", .mapping .address (.uint 256)⟩,
    ⟨"allowance", .mapping .address (.mapping .address (.uint 256))⟩]
  selectors := [("mint(address,uint256)", 0x40c10f19), ("burn(uint256)", 0x42966c68),
    ("approve(address,uint256)", 0x095ea7b3), ("renounce()", 0xb15be2f5),
    ("zeroBalance()", 0x4ed9af4c), ("balanceOf(address)", 0x70a08231),
    ("allowance(address,address)", 0xdd62ed3e), ("owner()", 0x8da5cb5b)]
  events := [
    ⟨"Transfer", [⟨some .address, true⟩, ⟨some .address, true⟩, ⟨some (.uint 256), false⟩], false,
      0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef⟩]

end RatsolTest.ZeroAddress
