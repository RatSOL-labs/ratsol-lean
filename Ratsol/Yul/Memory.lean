import EvmYul.MachineStateOps
import Ratsol.Abi.Calldata

/-!
# Memory: `mstore` then `return`

Enough about EVMYulLean's memory to read the return data of `mstore(p, v)` followed by
`return(p, 32)`, when each `mstore` writes at or past the current end of memory (as in Owner's
getter, which starts from empty memory): the 32 returned bytes are `v.toByteArray`, whose value is `v`.
Writes inside existing memory are not covered yet.

EVMYulLean keeps the byte conversion `toBytes'` and its round-trip lemma private, so they are opened
here with `open private`.
-/

namespace Ratsol.Yul

open EvmYul

open private toBytes' fromBytes'_toBytes' toBytes'_UInt256_le from EvmYul.UInt256

/-- The bytes of `v.toByteArray`: zeros, then `v` big-endian without leading zeros. -/
theorem toByteArray_toList (v : UInt256) :
    v.toByteArray.data.toList
      = List.replicate (32 - (toBytes' v.toNat).length) 0 ++ (toBytes' v.toNat).reverse := by
  simp [UInt256.toByteArray, ffi.ByteArray.zeroesNat, ByteArray.size, BE, toBytesBigEndian]

/-- `UInt256.toByteArray` always gives 32 bytes. -/
theorem size_toByteArray (v : UInt256) : v.toByteArray.size = 32 := by
  have h := toBytes'_UInt256_le v.val.isLt
  have := congrArg List.length (toByteArray_toList v)
  simp only [Array.length_toList, List.length_append, List.length_replicate, List.length_reverse] at this
  show v.toByteArray.data.size = 32
  rw [this]; unfold UInt256.toNat; omega

/-- Reading back a word written as bytes gives the word. -/
theorem uInt256OfByteArray_toByteArray (v : UInt256) : uInt256OfByteArray v.toByteArray = v := by
  show UInt256.ofNat (fromBytes' v.toByteArray.data.toList.reverse) = v
  rw [toByteArray_toList, List.reverse_append, List.reverse_reverse, List.reverse_replicate,
    Ratsol.Abi.fromBytes'_append]
  have hz : ∀ k, fromBytes' (List.replicate k (0 : UInt8)) = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, fromBytes', ih]
  rw [hz, Nat.mul_zero, Nat.add_zero, fromBytes'_toBytes']
  apply Ratsol.UInt256.ext'
  rw [Ratsol.UInt256.val_ofNat]
  exact Nat.mod_eq_of_lt v.val.isLt

/-- Writing a 32-byte word at or past the end of memory: the gap is filled with zeros. -/
theorem write_past_end (src dest : ByteArray) (addr : Nat) (hs : src.size = 32) (hd : dest.size ≤ addr) :
    src.write 0 dest addr 32 = dest ++ ffi.ByteArray.zeroesNat (addr - dest.size) ++ src := by
  unfold ByteArray.write
  simp only [show (32 : Nat) ≠ 0 by decide, ite_false, hs, show ¬ (0 ≥ 32) by decide]
  have hs' : src.data.size = 32 := hs
  have hd' : dest.data.size ≤ addr := hd
  rw [ByteArray.ext_iff, ← Array.toList_inj]
  simp only [ByteArray.copySlice, ByteArray.data_append, ffi.ByteArray.zeroesNat, ByteArray.size]
  have hd'' : dest.size ≤ addr := hd
  have hl : dest.data.toList.length = dest.size := Array.length_toList
  simp only [Array.toList_append, List.append_assoc]
  simp [hs', List.take_of_length_le (show dest.data.toList.length ≤ addr by omega),
    show dest.size + (addr - dest.size) - (addr + 32) = 0 by omega,
    show addr - dest.size - (addr + 32 - dest.size) = 0 by omega,
    List.take_of_length_le (show src.data.toList.length ≤ 32 by simp [hs'])]

/-- Reading the last 32 bytes. -/
theorem readWithPadding_append (a b : ByteArray) (p : Nat) (ha : a.size = p) (hb : b.size = 32) :
    (a ++ b).readWithPadding p 32 = b := by
  subst ha
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  rw [ByteArray.ext_iff]
  simp [ByteArray.size_append, hb, ffi.ByteArray.zeroesNat]

theorem size_zeroesNat (n : Nat) : (ffi.ByteArray.zeroesNat n).size = n := by
  simp [ffi.ByteArray.zeroesNat, ByteArray.size]

/-- `mstore(p, v)` at or past the end of memory appends zeros up to `p`, then `v`'s 32 bytes. -/
theorem mstore_memory (ms : MachineState) (p v : UInt256) (h : ms.memory.size ≤ p.toNat) :
    (ms.mstore p v).memory = ms.memory ++ ffi.ByteArray.zeroesNat (p.toNat - ms.memory.size) ++ v.toByteArray :=
  write_past_end _ _ _ (size_toByteArray v) h

/-- `return(p, s)` sets the return data to `s` bytes of memory from `p`. -/
theorem evmReturn_H_return (ms : MachineState) (p s : UInt256) :
    (ms.evmReturn p s).H_return = ms.memory.readWithPadding p.toNat s.toNat := rfl

end Ratsol.Yul
