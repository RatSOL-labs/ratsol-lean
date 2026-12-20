import EvmYul.MachineStateOps
import Ratsol.Abi.Calldata

/-!
# Memory: `mstore`, `return` and `keccak256`

Enough about EVMYulLean's memory for two patterns of `solc`'s output.

- `mstore(p, v)` followed by `return(p, 32)`, when each `mstore` writes at or past the current end
  of memory (as in Owner's getter, which starts from empty memory): the 32 returned bytes are
  `v.toByteArray`, whose value is `v`.
- The slot of a mapping entry: `mstore(64, 0x80)` at the start of the call, then `mstore(0, k)`,
  `mstore(32, p)` and `keccak256(0, 64)`. Memory then holds three words, and the lemmas below keep it
  in that form (`write_words_0`, `write_words_32`), so `keccak256(0, 64)` hashes exactly `k` and `p`
  (`read_words_64`). The writes at 0 and 32 land inside memory that already exists.

Not covered: writes of other lengths (`mstore8`, `calldatacopy`, ...), and 32-byte writes into
memory that is not in one of the two shapes above.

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

/-! ## Writes inside existing memory, and `keccak256` -/

/-- Writing a 32-byte word over the 32 bytes that follow a prefix of size `p`. -/
theorem write_inside (src a b c : ByteArray) (p : Nat) (hs : src.size = 32) (ha : a.size = p)
    (hb : b.size = 32) :
    src.write 0 (a ++ b ++ c) p 32 = a ++ src ++ c := by
  obtain ⟨⟨ls⟩⟩ := src; obtain ⟨⟨la⟩⟩ := a
  obtain ⟨⟨lb⟩⟩ := b; obtain ⟨⟨lc⟩⟩ := c
  simp only [ByteArray.size, List.size_toArray] at hs ha hb
  subst ha
  unfold ByteArray.write
  simp only [ByteArray.size, ByteArray.copySlice, ffi.ByteArray.zeroesNat, ByteArray.data_append,
    List.size_toArray, Array.size_append, hs, hb]
  rw [ByteArray.ext_iff, ← Array.toList_inj]
  have e1 : la.length - (la.length + 32 + lc.length) = 0 := by omega
  have e2 : la.length + 32 + lc.length - (la.length + 32) = lc.length := by omega
  simp [List.drop_append, hb, e1, e2, List.take_of_length_le, hs]

/-- Reading `n` bytes from 0 when memory starts with exactly those `n` bytes. -/
theorem readWithPadding_prefix (a c : ByteArray) (n : Nat) (ha : a.size = n) (hn : n < 2 ^ 64) :
    (a ++ c).readWithPadding 0 n = a := by
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  have hn' : ¬ (n ≥ 2 ^ 64) := by omega
  simp only [hn', ite_false]
  by_cases h0 : n = 0
  · subst h0
    have : a = .empty := by
      rw [ByteArray.ext_iff]; exact Array.eq_empty_of_size_eq_zero ha
    subst this
    by_cases hc : 0 ≥ (ByteArray.empty ++ c).size
    · simp [ffi.ByteArray.zeroesNat]; rfl
    · simp only [hc, ite_false, Nat.zero_le, Nat.min_eq_left, Nat.zero_add, ByteArray.extract_same]
      simp [ffi.ByteArray.zeroesNat]; rfl
  · have hsz : ¬ (0 ≥ (a ++ c).size) := by rw [ByteArray.size_append]; omega
    have hmin : min n (a ++ c).size = n := by rw [ByteArray.size_append]; omega
    simp only [hsz, ite_false, hmin, Nat.zero_add]
    have he : (a ++ c).extract 0 n = a := by
      rw [ByteArray.ext_iff, ByteArray.data_extract, ByteArray.data_append]
      rw [Array.extract_append, Array.extract_eq_self_of_le (by rw [← ha]; rfl)]
      have ha2 : a.data.size = n := ha
      simp [ha2]
    rw [he, ha]
    simp only [Nat.sub_self, ffi.ByteArray.zeroesNat, Array.replicate_zero]
    exact ByteArray.append_empty

/-- The zero word is 32 zero bytes. -/
theorem toByteArray_zero : (UInt256.ofNat 0).toByteArray = ffi.ByteArray.zeroesNat 32 := by
  rw [ByteArray.ext_iff, ← Array.toList_inj, toByteArray_toList]
  simp [toBytes', ffi.ByteArray.zeroesNat]

/-- `mstore(p, v)` writes `v`'s 32 bytes at `p`. -/
theorem mstore_memory_eq (ms : MachineState) (p v : UInt256) :
    (ms.mstore p v).memory = v.toByteArray.write 0 ms.memory p.toNat 32 := rfl

/-- `keccak256(p, s)` hashes `s` bytes of memory from `p`. -/
theorem keccak256_fst (ms : MachineState) (p s : UInt256) :
    (ms.keccak256 p s).1
      = .ofNat (fromByteArrayBigEndian (ffi.KEC (ms.memory.readWithPadding p.toNat s.toNat))) := rfl

/-- `keccak256` leaves memory as it is. -/
theorem keccak256_memory (ms : MachineState) (p s : UInt256) : (ms.keccak256 p s).2.memory = ms.memory := rfl

/-- `mstore(64, x)` on empty memory: two zero words, then `x`. -/
theorem write_empty_64 (x : UInt256) :
    x.toByteArray.write 0 (ByteArray.mk #[]) 64 32
      = (UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 0).toByteArray ++ x.toByteArray := by
  rw [write_past_end _ _ _ (size_toByteArray x) (by decide), toByteArray_zero]
  rw [ByteArray.ext_iff, ← Array.toList_inj]
  simp [ffi.ByteArray.zeroesNat, ByteArray.size]

/-- `mstore(0, v)` on three words replaces the first. -/
theorem write_words_0 (v a b c : UInt256) :
    v.toByteArray.write 0 (a.toByteArray ++ b.toByteArray ++ c.toByteArray) 0 32
      = v.toByteArray ++ b.toByteArray ++ c.toByteArray := by
  have h := write_inside v.toByteArray .empty a.toByteArray (b.toByteArray ++ c.toByteArray) 0
    (size_toByteArray v) rfl (size_toByteArray a)
  simp only [ByteArray.empty_append] at h
  simp only [ByteArray.append_assoc]
  exact h

/-- `mstore(32, v)` on three words replaces the second. -/
theorem write_words_32 (v a b c : UInt256) :
    v.toByteArray.write 0 (a.toByteArray ++ b.toByteArray ++ c.toByteArray) 32 32
      = a.toByteArray ++ v.toByteArray ++ c.toByteArray :=
  write_inside _ _ _ _ 32 (size_toByteArray v) (size_toByteArray a) (size_toByteArray b)

/-- `keccak256(0, 64)` on three words hashes the first two. -/
theorem read_words_64 (a b c : UInt256) :
    (a.toByteArray ++ b.toByteArray ++ c.toByteArray).readWithPadding 0 64
      = a.toByteArray ++ b.toByteArray :=
  readWithPadding_prefix _ _ 64 (by rw [ByteArray.size_append, size_toByteArray, size_toByteArray])
    (by decide)

end Ratsol.Yul
