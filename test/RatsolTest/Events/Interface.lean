import Ratsol.Solc.CrossCheck

/-!
# Contracts that emit events: state variables, selectors and events
-/

namespace RatsolTest.Events

open Ratsol.Layout Ratsol.Solc

/-- The state variables, selectors and events of `Events.sol` and `EventsBuggy.sol`. -/
def handWritten : Expected where
  vars := [⟨"balances", .mapping .address (.uint 256)⟩, ⟨"supply", .uint 256⟩, ⟨"paused", .bool⟩,
    ⟨"owner", .address⟩]
  selectors := [("ping(uint256)", 0x773acdef), ("pause(bool)", 0x02329a29),
    ("transferOwnership(address)", 0xf2fde38b),
    ("transfer(address,uint256)", 0xa9059cbb), ("balances(address)", 0x27e235e3),
    ("supply()", 0x047fc9aa), ("paused()", 0x5c975abb), ("owner()", 0x8da5cb5b)]
  events := [
    ⟨"Ping", [⟨some (.uint 256), false⟩], true,
      0x48257dc961b6f792c2b78a080dacfed693b660960a702de21cee364e20270e2f⟩,
    ⟨"Paused", [⟨some .bool, false⟩], false,
      0x0e2fb031ee032dc02d8011dc50b816eb450cf856abd8261680dac74f72165bd2⟩,
    ⟨"Approval", [⟨some .address, true⟩, ⟨some (.uint 256), false⟩], false,
      0x1e4109814b4fb1210f81ef6540a9bf7e5834ff79536859d16d6398f0e417c44f⟩,
    ⟨"OwnershipTransferred", [⟨some .address, true⟩, ⟨some .address, true⟩], false,
      0x8be0079c531659141344cd1fd0a4f28419497f9722a3daafe3b4186f6b6457e0⟩,
    ⟨"Transfer", [⟨some .address, true⟩, ⟨some .address, true⟩, ⟨some (.uint 256), false⟩], false,
      0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef⟩,
    ⟨"Moved", [⟨some .address, true⟩, ⟨some .address, true⟩, ⟨some (.uint 256), true⟩,
        ⟨some (.uint 256), false⟩, ⟨some (.uint 256), false⟩], false,
      0x1664c01c1ce56f52982f64f605422c3dc88f4ca81febb30847e5c81ee9658dd5⟩]

end RatsolTest.Events
