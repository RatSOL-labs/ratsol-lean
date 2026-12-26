import Ratsol.Solc.CrossCheck

/-!
# A mapping inside a mapping: state variables and selectors
-/

namespace RatsolTest.Allowance

open Ratsol.Layout Ratsol.Solc

/-- The state variables and selectors of `Allowance.sol` and `AllowanceBuggy.sol`. -/
def handWritten : Expected where
  vars := [⟨"balances", .mapping .address (.uint 256)⟩,
    ⟨"allowance", .mapping .address (.mapping .address (.uint 256))⟩, ⟨"supply", .uint 256⟩,
    ⟨"owner", .address⟩]
  selectors := [("approve(address,uint256)", 0x095ea7b3), ("increase(address,uint256)", 0x522afaec),
    ("revokeForOwner(address)", 0x167c83ba),
    ("transferFrom(address,address,uint256)", 0x23b872dd),
    ("allowance(address,address)", 0xdd62ed3e), ("balances(address)", 0x27e235e3),
    ("supply()", 0x047fc9aa), ("owner()", 0x8da5cb5b)]

end RatsolTest.Allowance
