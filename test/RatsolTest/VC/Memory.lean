import Ratsol.VC.Step

/-!
# Memory during symbolic execution

`vc_simp` follows memory through the free memory pointer, the slot computations of mappings and
`solc`'s return of one word, at `128` or at the free memory pointer read back with `mload(64)`. The
first three forms below are those of a getter of a mapping (Vault's `balances`), of a getter of a
plain variable (Tally's `total`) and of the end of Token's `transfer`. The next three come after an
event, whose data is written past the first three words and stays there, and the last two read the
free memory pointer after `log0` with data and without.

The rest is memory with several words past the first three, as an array, `abi.encode` or a `string`
leaves it: words read back at any of their addresses, one of them symbolic, and what `calldatacopy`
and `mcopy` do to them.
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

/-- After an event with two words of data at the free memory pointer. -/
def afterEvent (v w : UInt256) : MachineState :=
  ((ms0.mstore (.ofNat 64) (.ofNat 128)).mstore (.ofNat 128) v).mstore (.ofNat 160) w

-- the free memory pointer, which the event leaves as it is
example (v w : UInt256) : ((afterEvent v w).mload (.ofNat 64)).1 = .ofNat 128 := by
  vc_simp [afterEvent, ms0]

-- the bytes hashed for the slot of a mapping entry
example (v w k p : UInt256) :
    (((afterEvent v w).mstore (.ofNat 0) k).mstore (.ofNat 32) p).memory.readWithPadding 0 64
      = k.toByteArray ++ p.toByteArray := by
  vc_simp [afterEvent, ms0]

-- the return of one word, written over the event's data
example (v w r : UInt256) :
    (((afterEvent v w).mstore (.ofNat 128) r).evmReturn (.ofNat 128) (.ofNat 32)).H_return
      = r.toByteArray := by
  vc_simp [afterEvent, ms0]

-- `log0(128, 64)`, then `mload(64)`
example (v w : UInt256) (s : SharedState .Yul) :
    ((({ s with toMachineState := afterEvent v w }.logOp (.ofNat 128) (.ofNat 64)
      #[]).toMachineState).mload (.ofNat 64)).1 = .ofNat 128 := by
  vc_simp [afterEvent, ms0]

-- `log0(0, 0)`, an event without data, when memory is still three words
example (s : SharedState .Yul) :
    ((({ s with toMachineState := ms0.mstore (.ofNat 64) (.ofNat 128) }.logOp (.ofNat 0) (.ofNat 0)
      #[]).toMachineState).mload (.ofNat 64)).1 = .ofNat 128 := by
  vc_simp [ms0]

/-! ## Several words -/

/-- `uint256[2] memory values = [v, w]`, as `solc` writes it. -/
def afterArray (v w : UInt256) : MachineState :=
  ((ms0.mstore (.ofNat 64) (.ofNat 192)).mstore (.ofNat 128) v).mstore (.ofNat 160) w

-- `values[0]` and `values[1]`
example (v w : UInt256) : ((afterArray v w).mload (.ofNat 128)).1 = v := by
  vc_simp [afterArray, ms0]
example (v w : UInt256) : ((afterArray v w).mload (.ofNat 160)).1 = w := by
  vc_simp [afterArray, ms0]

-- `values[i]`, with the bound that `solc` checks
example (v w : UInt256) (i : Nat) (hi : i < 2) :
    ((afterArray v w).mload (.ofNat ((128 + i * 32) % 2 ^ 256))).1 = if i = 0 then v else w := by
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl <;> vc_simp [afterArray, ms0]

-- a word written over, and one that was never written
example (v w x : UInt256) :
    (((afterArray v w).mstore (.ofNat 128) x).mload (.ofNat 128)).1 = x := by
  vc_simp [afterArray, ms0]
example (v w x : UInt256) :
    (((afterArray v w).mstore (.ofNat 256) x).mload (.ofNat 224)).1 = .ofNat 0 := by
  vc_simp [afterArray, ms0]

-- `abi.encode(v)`: the data first, then its length and the free memory pointer
example (v : UInt256) :
    let ms := ((ms0.mstore (.ofNat 160) v).mstore (.ofNat 128) (.ofNat 32)).mstore (.ofNat 64)
      (.ofNat 192)
    (ms.mload (.ofNat 128)).1 = .ofNat 32 ∧ (ms.mload (.ofNat 160)).1 = v
      ∧ (ms.mload (.ofNat 64)).1 = .ofNat 192 := by
  vc_simp [ms0]

-- `mstore(0, v)`, `return(0, 32)` in a call that writes no free memory pointer
example (v : UInt256) :
    ((ms0.mstore (.ofNat 0) v).evmReturn (.ofNat 0) (.ofNat 32)).H_return = v.toByteArray := by
  vc_simp [ms0]

/-! ## Copies -/

/-- `new uint256[](2)`: the length, then two words cleared by copying from past the calldata. -/
def afterNew (cd : ByteArray) : MachineState :=
  Ratsol.VC.copyCalldata
    ((ms0.mstore (.ofNat 64) (.ofNat 224)).mstore (.ofNat 128) (.ofNat 2)) cd (.ofNat 160)
    (.ofNat 36) (.ofNat 64)

-- the length and the free memory pointer, which the copy leaves
example (cd : ByteArray) : ((afterNew cd).mload (.ofNat 128)).1 = .ofNat 2 := by
  vc_simp [afterNew, ms0]
example (cd : ByteArray) : ((afterNew cd).mload (.ofNat 64)).1 = .ofNat 224 := by
  vc_simp [afterNew, ms0]

-- a word written over what was copied
example (cd : ByteArray) (v : UInt256) :
    (((afterNew cd).mstore (.ofNat 192) v).mload (.ofNat 192)).1 = v := by
  vc_simp [afterNew, ms0]

-- the bytes hashed for the slot of a mapping entry, after a copy
example (cd : ByteArray) (k p : UInt256) :
    (((afterNew cd).mstore (.ofNat 0) k).mstore (.ofNat 32) p).memory.readWithPadding 0 64
      = k.toByteArray ++ p.toByteArray := by
  vc_simp [afterNew, ms0]

-- `mcopy` of a word, which leaves its source
example (v w : UInt256) :
    let ms := (afterArray v w).mcopy (.ofNat 192) (.ofNat 160) (.ofNat 32)
    (ms.mload (.ofNat 192)).1 = w ∧ (ms.mload (.ofNat 160)).1 = w := by
  vc_simp [afterArray, ms0]

end RatsolTest.VC
