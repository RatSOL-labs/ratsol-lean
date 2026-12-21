import RatsolTest.Diff.Case

/-!
# Differential cases: memory, calldata, storage, hashing and the call environment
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
  { name := "storageReadWrite"
    code := <yul {
      sstore(1, sload(0))
      sstore(0, 0)
      sstore(2, sload(5))
      sstore(not(0), 3)
      sstore(4, sload(not(0)))
    } >
    tx := { storage := [(0, 5), (3, 7)] } },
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
