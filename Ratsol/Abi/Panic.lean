import Ratsol.Abi.Calldata
import Ratsol.Yul.Memory

/-!
# The `Panic(uint256)` error

`solc` reports failed checks it inserts itself (arithmetic overflow, division by zero, `assert`, an
array index out of bounds, ...) by reverting with the ABI encoding of the error `Panic(uint256)`: the
selector `0x4e487b71`, then the panic code as one word. Checked arithmetic that overflows uses code
`0x11`, a failing `assert` code `0x01`.

In `solc` 0.8.39's optimized Yul (Vault's `deposit`, Tally's `checked_add_uint256`, Token's
`transfer`, Range's `assert`), the panic is three statements (Token's prints the length as `36`, the same number):

```
mstore(0, shl(224, 0x4e487b71))
mstore(4, code)
revert(0, 0x24)
```

The second write starts inside the first word, so the 36 bytes `revert` returns are the selector
followed by the code's word. `panic_H_return` states this for any memory the statements start from.

EVMYulLean's Yul `revert` ends the call with `Revert` carrying the bytes it returns (since the fork's
`ratsol-v0.5`), so a theorem about a call can state its revert data (`Ratsol.Yul.revertData`).
`panic_H_return` gives those bytes from the machine state that `revert(0, 0x24)` reads.
-/

namespace Ratsol.Abi

open EvmYul Ratsol.Yul

/-- The selector of `Panic(uint256)`: the first 4 bytes of `keccak256("Panic(uint256)")`. -/
def panicSelector : Nat := 0x4e487b71

/-- The panic code of checked arithmetic that overflows or underflows. -/
def panicOverflow : Nat := 0x11

/-- The panic code of a failing `assert`. -/
def panicAssert : Nat := 0x01

/-- The revert data of `Panic(code)`: the selector, then `code` as a 32-byte word. It is encoded like
a call with one static argument. -/
def panicData (code : Nat) : ByteArray := calldataOf panicSelector [code]

/-- The revert data of an overflow, byte by byte. -/
example : (panicData panicOverflow).data.toList =
    [0x4e, 0x48, 0x7b, 0x71] ++ List.replicate 31 0 ++ [0x11] := by decide

/-- The revert data of a failing `assert`, byte by byte. -/
example : (panicData panicAssert).data.toList =
    [0x4e, 0x48, 0x7b, 0x71] ++ List.replicate 31 0 ++ [0x01] := by decide

/-- `solc`'s panic: after `mstore(0, shl(224, 0x4e487b71))` and `mstore(4, code)` on any memory,
`revert(0, 0x24)` returns exactly `panicData code`. -/
theorem panic_H_return (ms : MachineState) (code : Nat) :
    (((ms.mstore (.ofNat 0) (.ofNat (panicSelector * 2 ^ 224))).mstore (.ofNat 4)
      (.ofNat code)).evmRevert (.ofNat 0) (.ofNat 0x24)).H_return = panicData code := by
  rw [show ∀ (m : MachineState) a b, (m.evmRevert a b).H_return = (m.evmReturn a b).H_return from
    fun _ _ _ => rfl, evmReturn_H_return]
  -- The first write: the selector, then 28 zero bytes.
  have hw : beBytes 32 (UInt256.ofNat (panicSelector * 2 ^ 224)).toNat
      = beBytes 4 panicSelector ++ beBytes 28 0 := by
    have e1 : (UInt256.ofNat (panicSelector * 2 ^ 224)).toNat / 256 ^ 28 = panicSelector := by
      simp [panicSelector]
    have e2 : beBytes 28 (UInt256.ofNat (panicSelector * 2 ^ 224)).toNat = beBytes 28 0 := by
      rw [← beBytes_mod]; simp [panicSelector]
    rw [show (32 : Nat) = 4 + 28 from rfl, beBytes_add, e1, e2]
  have h1 := mstore_toList ms (.ofNat 0) (.ofNat (panicSelector * 2 ^ 224))
  rw [hw] at h1
  simp only [Ratsol.UInt256.toNat_ofNat, Nat.zero_mod, Nat.zero_sub, List.replicate_zero,
    List.append_nil, List.take_zero, List.nil_append, Nat.zero_add] at h1
  set m1 := ms.mstore (.ofNat 0) (.ofNat (panicSelector * 2 ^ 224))
  have hs1 : 32 ≤ m1.memory.size := by
    show 32 ≤ m1.memory.data.toList.length
    rw [h1]; simp; omega
  -- The second write keeps the selector and puts the code's word after it.
  have h2 := mstore_toList m1 (.ofNat 4) (.ofNat code)
  simp only [Ratsol.UInt256.toNat_ofNat, show 4 % 2 ^ 256 = 4 from rfl,
    show 4 - m1.memory.size = 0 by omega, List.replicate_zero, List.append_nil] at h2
  rw [h1] at h2
  simp only [List.append_assoc,
    List.take_append_of_le_length (show 4 ≤ (beBytes 4 panicSelector).length by simp),
    List.take_of_length_le (show (beBytes 4 panicSelector).length ≤ 4 by simp)] at h2
  have hc : beBytes 32 (code % 2 ^ 256) = beBytes 32 code := beBytes_mod 32 code
  rw [hc, ← List.append_assoc] at h2
  set m2 := m1.mstore (.ofNat 4) (.ofNat code)
  have hm : m2.memory = panicData code ++ ⟨⟨List.drop (4 + 32) (beBytes 4 panicSelector ++
      (beBytes 28 0 ++ List.drop 32 ms.memory.data.toList))⟩⟩ := by
    rw [ByteArray.ext_iff, ← Array.toList_inj, h2]
    simp [panicData, calldataOf]
  rw [hm]
  exact readWithPadding_prefix _ _ 36 (by simp [panicData]) (by decide)

end Ratsol.Abi
