import Ratsol.VC.Step

/-!
# Memory during symbolic execution

`vc_simp` follows memory through the free memory pointer, the slot computations of mappings and
`solc`'s return of one word, at `128` or at the free memory pointer read back with `mload(64)`. The
three forms below are those of a getter of a mapping (Vault's `balances`), of a getter of a plain
variable (Tally's `total`) and of the end of Token's `transfer`.
-/

namespace RatsolTest.VC

open EvmYul

/-- Machine state at the start of a call, as the harness builds it. -/
def ms0 : MachineState :=
  { gasAvailable := .ofNat 0, activeWords := .ofNat 0, memory := ⟨#[]⟩, returnData := ⟨#[]⟩,
    H_return := ⟨#[]⟩ }

/-- The free memory pointer and the slot of `m[k]` for a mapping at slot 0. -/
def afterSlot (k : UInt256) : MachineState :=
  ((((ms0.mstore (.ofNat 64) (.ofNat 128)).mstore (.ofNat 0) k).mstore (.ofNat 32) (.ofNat 0)).keccak256
    (.ofNat 0) (.ofNat 64)).2

-- `mstore(128, v)`, `return(128, 32)` after a slot computation
example (k v : UInt256) :
    (((afterSlot k).mstore (.ofNat 128) v).evmReturn (.ofNat 128) (.ofNat 32)).H_return
      = v.toByteArray := by
  vc_simp [afterSlot, ms0]

-- `mload(64)`, `mstore`, `return` of one word, right after the free memory pointer
example (v : UInt256) :
    let ms := ms0.mstore (.ofNat 64) (.ofNat 128)
    (((ms.mload (.ofNat 64)).2.mstore (ms.mload (.ofNat 64)).1 v).evmReturn (ms.mload (.ofNat 64)).1
      (.ofNat 32)).H_return = v.toByteArray := by
  vc_simp [ms0]

-- the same after a slot computation
example (k v : UInt256) :
    let ms := afterSlot k
    (((ms.mload (.ofNat 64)).2.mstore (ms.mload (.ofNat 64)).1 v).evmReturn (ms.mload (.ofNat 64)).1
      (.ofNat 32)).H_return = v.toByteArray := by
  vc_simp [afterSlot, ms0]

end RatsolTest.VC
