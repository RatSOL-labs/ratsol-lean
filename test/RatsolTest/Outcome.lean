/-!
# Printing call outcomes in the concrete scenarios

The scenarios print each outcome as text and compare it with the expected text, the same check the
Foundry tests in ratsol-examples make on the EVM. A revert prints its revert data, if any.
-/

namespace RatsolTest

/-- Bytes as `0x` followed by two lowercase hex digits per byte. -/
def hexOfBytes (b : ByteArray) : String :=
  "0x" ++ String.join (b.toList.map fun x =>
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    if s.length = 1 then "0" ++ s else s)

/-- A revert: `Revert`, then its revert data unless it is empty. -/
def showRevert (data : ByteArray) : String :=
  if data.size = 0 then "Revert" else s!"Revert data={hexOfBytes data}"

/-- The expected outcome of a checked addition that overflows: `Panic(0x11)`, written out byte by
byte (the encoding of `abi.encodeWithSignature("Panic(uint256)", 0x11)`). -/
def panicOverflowRevert : String :=
  "Revert data=0x4e487b710000000000000000000000000000000000000000000000000000000000000011"

/-- The expected outcome of a failing `assert`: `Panic(0x01)`, written out byte by byte (the encoding
of `abi.encodeWithSignature("Panic(uint256)", 0x01)`). -/
def panicAssertRevert : String :=
  "Revert data=0x4e487b710000000000000000000000000000000000000000000000000000000000000001"

/-- The expected outcome of `require(..., "insufficient balance")`: `Error("insufficient balance")`,
written out byte by byte (selector, offset 32, length 20, the message padded to 32 bytes). -/
def insufficientBalanceRevert : String :=
  "Revert data=0x08c379a000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000014696e73756666696369656e742062616c616e6365000000000000000000000000"

/-- The expected outcome of `require(..., "frozen")`: `Error("frozen")`, written out byte by byte
(selector, offset 32, length 6, the message padded to 32 bytes). -/
def frozenRevert : String :=
  "Revert data=0x08c379a00000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000666726f7a656e0000000000000000000000000000000000000000000000000000"

/-- The expected outcome of `require(..., "not keeper")`: `Error("not keeper")`, written out byte by
byte (selector, offset 32, length 10, the message padded to 32 bytes). -/
def notKeeperRevert : String :=
  "Revert data=0x08c379a00000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000a6e6f74206b656570657200000000000000000000000000000000000000000000"

/-- The expected outcome of `require(..., "not seller")`: `Error("not seller")`, written out byte by
byte (selector, offset 32, length 10, the message padded to 32 bytes). -/
def notSellerRevert : String :=
  "Revert data=0x08c379a00000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000a6e6f742073656c6c657200000000000000000000000000000000000000000000"

/-- The expected outcome of `require(..., "not later")`: `Error("not later")`, written out byte by
byte (selector, offset 32, length 9, the message padded to 32 bytes). -/
def notLaterRevert : String :=
  "Revert data=0x08c379a0000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000096e6f74206c617465720000000000000000000000000000000000000000000000"

end RatsolTest
