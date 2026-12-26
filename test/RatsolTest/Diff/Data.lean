import RatsolTest.Diff.Case

/-!
# Differential cases: memory, calldata, storage, hashing and the call environment

`packedFields` runs `solc`'s reads and writes of packed state variables (two `uint128` in one slot,
a `bool` next to an `address`) on slots whose other bits are set.
-/

namespace RatsolTest.Diff.Data

open RatsolTest.Diff

/-- Calldata from a list of byte values. -/
def bytes (xs : List Nat) : ByteArray := ⟨(xs.map UInt8.ofNat).toArray⟩

/-- 40 bytes of calldata: 0x01, 0x02, ..., 0x28. -/
def calldata40 : ByteArray := bytes ((List.range 40).map (· + 1))

def cases : List DiffCase := [
  { name := "memoryUnaligned"
    code := <yul {
      mstore(1, not(0))
      sstore(0, mload(0))
      sstore(1, mload(1))
      sstore(2, mload(2))
      sstore(3, msize())
    } > },
  { name := "memoryExpansion"
    code := <yul {
      sstore(0, msize())
      pop(mload(200))
      sstore(1, msize())
      sstore(2, mload(1000))
      sstore(3, msize())
    } > },
  { name := "mstore8"
    code := <yul {
      mstore8(0, 0x1234)
      mstore8(31, 0xab)
      sstore(0, mload(0))
      sstore(1, msize())
    } > },
  { name := "returnPastWrittenMemory"
    code := <yul {
      mstore(0, 5)
      return(16, 64)
    } > },
  { name := "revertWithData"
    code := <yul {
      sstore(0, 1)
      mstore(0, 0x1234)
      revert(0, 32)
    } >
    tx := { storage := [(0, 9)] } },
  { name := "revertPastWrittenMemory"
    code := <yul {
      mstore(0, 5)
      revert(16, 64)
    } > },
  { name := "revertPanicLayout"
    code := <yul {
      mstore(0, shl(224, 0x4e487b71))
      mstore(4, 0x11)
      revert(0, 0x24)
    } > },
  { name := "revertErrorStringLayout"
    code := <yul {
      mstore(64, 128)
      mstore(0, 7)
      mstore(32, 0)
      let p := mload(64)
      mstore(p, shl(229, 4594637))
      mstore(add(p, 4), 32)
      mstore(add(p, 36), 20)
      mstore(add(p, 68), 0x696e73756666696369656e742062616c616e6365000000000000000000000000)
      revert(p, 100)
    } > },
  { name := "returnZeroLength"
    code := <yul {
      mstore(0, 5)
      return(1000, 0)
    } > },
  { name := "calldata"
    code := <yul {
      sstore(0, calldataload(0))
      sstore(1, calldataload(30))
      sstore(2, calldataload(100))
      sstore(3, calldatasize())
      sstore(4, calldataload(not(0)))
      calldatacopy(0, 20, 40)
      return(0, 64)
    } >
    tx := { calldata := calldata40 } },
  { name := "calldatacopyPastEnd"
    code := <yul {
      mstore(0, not(0))
      mstore(32, not(0))
      calldatacopy(4, 36, 16)
      calldatacopy(40, calldatasize(), 8)
      calldatacopy(1000, 0, 0)
      sstore(0, msize())
      calldatacopy(60, not(0), 40)
      sstore(1, msize())
      return(0, 128)
    } >
    tx := { calldata := calldata40 } },
  { name := "mcopy"
    code := <yul {
      calldatacopy(0, 0, 40)
      mcopy(64, 4, 32)
      sstore(0, msize())
      mcopy(130, 0, 5)
      sstore(1, msize())
      return(0, 160)
    } >
    tx := { calldata := calldata40 } },
  { name := "mcopyOverlap"
    code := <yul {
      calldatacopy(0, 0, 40)
      calldatacopy(64, 0, 40)
      mcopy(8, 0, 32)
      mcopy(64, 72, 32)
      return(0, 128)
    } >
    tx := { calldata := calldata40 } },
  { name := "mcopyPastWrittenMemory"
    code := <yul {
      mstore(0, not(0))
      mstore(32, not(0))
      mcopy(1000, 2000, 0)
      sstore(0, msize())
      mcopy(8, 60, 16)
      sstore(1, msize())
      mcopy(40, 500, 8)
      sstore(2, msize())
      return(0, 96)
    } > },
  { name := "storageReadWrite"
    code := <yul {
      sstore(1, sload(0))
      sstore(0, 0)
      sstore(2, sload(5))
      sstore(not(0), 3)
      sstore(4, sload(not(0)))
    } >
    tx := { storage := [(0, 5), (3, 7)] } },
  { name := "packedFields"
    code := <yul {
      sstore(2, and(sload(0), 0xffffffffffffffffffffffffffffffff))
      sstore(3, shr(128, sload(0)))
      sstore(0, or(and(sload(0), not(0xffffffffffffffffffffffffffffffff)), 3))
      let w := sload(0)
      sstore(0, or(and(w, 0xffffffffffffffffffffffffffffffff), and(shl(128, 12), not(0xffffffffffffffffffffffffffffffff))))
      let k := sload(1)
      sstore(1, or(and(k, not(shl(160, 255))), and(shl(160, 1), shl(160, 255))))
      sstore(4, and(shr(160, sload(1)), 0xff))
      sstore(5, and(sload(1), sub(shl(160, 1), 1)))
    } >
    tx := { storage := [(0, 5 + 9 * 2 ^ 128), (1, 0xA11CE + 2 * 2 ^ 160 + 7 * 2 ^ 200)] } },
  { name := "transientStorage"
    code := <yul {
      tstore(0, 5)
      sstore(0, tload(0))
      sstore(1, tload(1))
    } > },
  { name := "keccak256"
    code := <yul {
      mstore(0, 1)
      sstore(0, keccak256(0, 32))
      sstore(1, keccak256(0, 0))
      sstore(2, keccak256(31, 1))
      sstore(3, msize())
    } > },
  { name := "environment"
    code := <yul {
      sstore(0, caller())
      sstore(1, callvalue())
      sstore(2, address())
      sstore(3, calldatasize())
      sstore(4, origin())
    } >
    tx := { caller := 0xCA11E2, value := 5, calldata := bytes [1, 2, 3] } }
]

end RatsolTest.Diff.Data
