import Ratsol.Abi.Panic

/-!
# `Panic(uint256)` as OpenZeppelin's `Panic` library writes it

`Panic.panic(code)` reverts with the same data as `solc`'s own checks (`Ratsol.Abi.Panic`), but
writes it with the selector at the end of the first word instead of its start:

```
mstore(0, 0x4e487b71)
mstore(0x20, code)
revert(0x1c, 0x24)
```

`panicLibrary_H_return` states that the 36 bytes returned are `panicData code`, for any memory the
statements start from.
-/

namespace Ratsol.Abi

open EvmYul Ratsol.Yul

/-- The panic code of a division or modulo by zero. -/
def panicDivision : Nat := 0x12

/-- The revert data of a division by zero, byte by byte. -/
example : (panicData panicDivision).data.toList =
    [0x4e, 0x48, 0x7b, 0x71] ++ List.replicate 31 0 ++ [0x12] := by decide

/-- After `mstore(0, 0x4e487b71)` and `mstore(0x20, code)` on any memory, `revert(0x1c, 0x24)`
returns exactly `panicData code`. -/
theorem panicLibrary_H_return (ms : MachineState) (code : Nat) :
    (((ms.mstore (.ofNat 0) (.ofNat panicSelector)).mstore (.ofNat 32)
      (.ofNat code)).evmRevert (.ofNat 28) (.ofNat 36)).H_return = panicData code := by
  rw [show ∀ (m : MachineState) a b, (m.evmRevert a b).H_return = (m.evmReturn a b).H_return from
    fun _ _ _ => rfl, evmReturn_H_return]
  -- The first write: 28 zero bytes, then the selector.
  have hw : beBytes 32 (UInt256.ofNat panicSelector).toNat
      = beBytes 28 0 ++ beBytes 4 panicSelector := by decide
  have h1 := mstore_toList ms (.ofNat 0) (.ofNat panicSelector)
  rw [hw] at h1
  simp only [Ratsol.UInt256.toNat_ofNat, Nat.zero_mod, Nat.zero_sub, List.replicate_zero,
    List.append_nil, List.take_zero, List.nil_append, Nat.zero_add] at h1
  set m1 := ms.mstore (.ofNat 0) (.ofNat panicSelector)
  have hs1 : 32 ≤ m1.memory.size := by
    show 32 ≤ m1.memory.data.toList.length
    rw [h1]; simp; omega
  -- The second write puts the code's word after it.
  have h2 := mstore_toList m1 (.ofNat 32) (.ofNat code)
  simp only [Ratsol.UInt256.toNat_ofNat, show 32 % 2 ^ 256 = 32 from rfl,
    show 32 - m1.memory.size = 0 by omega, List.replicate_zero, List.append_nil] at h2
  rw [h1, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
    show beBytes 32 (code % 2 ^ 256) = beBytes 32 code from beBytes_mod 32 code] at h2
  set m2 := m1.mstore (.ofNat 32) (.ofNat code)
  rw [List.append_assoc (beBytes 28 0), List.append_assoc (beBytes 28 0),
    ← List.append_assoc (beBytes 28 0)] at h2
  refine (readWithPadding_mid m2.memory _ _ _ h2 28 36 (by simp) (by simp) (by decide)
    (by decide)).trans ?_
  rw [ByteArray.ext_iff, ← Array.toList_inj]
  simp [panicData, calldataOf]

end Ratsol.Abi
