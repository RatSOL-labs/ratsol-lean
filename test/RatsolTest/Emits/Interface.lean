import Ratsol.Solc.CrossCheck

/-!
# Contracts with an `emits` clause for each function: state variables, selectors and events
-/

namespace RatsolTest.Emits

open Ratsol.Layout Ratsol.Solc

/-- The state variables, selectors and events of `Emits.sol` and `EmitsBuggy.sol`. -/
def handWritten : Expected where
  vars := [⟨"fee", .uint 256⟩]
  selectors := [("pay(address,uint128)", 0x66dfd216), ("tag(bytes4,int64,bytes20)", 0x49ac321e),
    ("reset()", 0xd826f88f), ("raise(uint128)", 0x97458d03), ("quiet()", 0xdc433dec),
    ("fee()", 0xddca3f43)]
  events := [
    ⟨"FeePaid", [⟨some .address, true⟩, ⟨some (.uint 256), false⟩], false,
      0x075a2720282fdf622141dae0b048ef90a21a7e57c134c76912d19d006b3b3f6f⟩,
    ⟨"Paid", [⟨some .address, true⟩, ⟨some .address, true⟩, ⟨some (.uint 256), false⟩], false,
      0x9def4e2802183d68ce90a6a226a2962b59298616c27165f12c4fbc5c84cdd778⟩,
    ⟨"Tagged", [⟨some (.fixedBytes 4), true⟩, ⟨some (.int 64), false⟩, ⟨some .bool, false⟩,
        ⟨some (.fixedBytes 20), false⟩], false,
      0x9b430620cfaaea1c2d2cefbc8ecf6ba73e872e23f9c7cc418d5fb02b33497b20⟩,
    ⟨"Reset", [], false, 0x6423db340205c829eeb91151b1c5d1dc6d7a2b8708b1621494e89ba90c87081e⟩,
    ⟨"Raised", [⟨some (.uint 256), false⟩], false,
      0xe9d70de532a802234faecfefff413d0f23be341dc7100135c98c39accc97ec09⟩]

end RatsolTest.Emits
