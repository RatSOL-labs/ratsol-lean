import Ratsol.Solc.CrossCheck

/-!
# Contracts that emit events: state variables and selectors
-/

namespace RatsolTest.Events

open Ratsol.Layout Ratsol.Solc

/-- The state variables and selectors of `Events.sol` and `EventsBuggy.sol`. -/
def handWritten : Expected where
  vars := [⟨"balances", .mapping .address (.uint 256)⟩, ⟨"supply", .uint 256⟩, ⟨"paused", .bool⟩,
    ⟨"owner", .address⟩]
  selectors := [("ping(uint256)", 0x773acdef), ("pause(bool)", 0x02329a29),
    ("transferOwnership(address)", 0xf2fde38b),
    ("transfer(address,uint256)", 0xa9059cbb), ("balances(address)", 0x27e235e3),
    ("supply()", 0x047fc9aa), ("paused()", 0x5c975abb), ("owner()", 0x8da5cb5b)]

end RatsolTest.Events
