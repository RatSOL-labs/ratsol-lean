import Ratsol.Yul.Memory

/-!
# Memory in creation code: `codecopy`, `datacopy` and `return`

Creation code copies bytes of its own code to memory: the constructor arguments, which follow the
creation bytecode, and the runtime object, which it then returns. Both land at or past the end of
memory (`write_slice_past_end`). The bytes are mostly concrete, the arguments are not, so the lemmas
here split memory around them: a read after a prefix reads the rest (`readWithPadding_append_ge`), a
read inside a prefix reads the prefix (`readWithPadding_append_le`), and the bytes copied from the
code are the part of the code they come from (`extract_append_le`, `extract_append_ge`).
-/

namespace Ratsol.Yul

open EvmYul

/-- The bytes `extract` takes, as a list. -/
theorem toList_extract (a : ByteArray) (s e : Nat) :
    (a.extract s e).data.toList = (a.data.toList.drop s).take (e - s) := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

/-- Bytes taken after a prefix `a` are bytes of the rest. -/
theorem extract_append_ge (a b : ByteArray) (s e : Nat) (hs : a.size ≤ s) :
    (a ++ b).extract s e = b.extract (s - a.size) (e - a.size) := by
  rw [ByteArray.ext_iff, ← Array.toList_inj, toList_extract, toList_extract, ByteArray.data_append,
    Array.toList_append]
  have ha : a.data.toList.length = a.size := Array.length_toList
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, ha,
    show e - a.size - (s - a.size) = e - s by omega]

/-- Bytes taken inside a prefix `a` are bytes of `a`. -/
theorem extract_append_le (a b : ByteArray) (s e : Nat) (he : e ≤ a.size) :
    (a ++ b).extract s e = a.extract s e := by
  rw [ByteArray.ext_iff, ← Array.toList_inj, toList_extract, toList_extract, ByteArray.data_append,
    Array.toList_append]
  have ha : a.data.toList.length = a.size := Array.length_toList
  rw [List.drop_append, List.take_append, List.length_drop, ha,
    show e - s - (a.size - s) = 0 by omega, List.take_zero, List.append_nil]

/-- The bytes after a prefix `a`, all of them. -/
theorem extract_append_right (a b : ByteArray) : (a ++ b).extract a.size (a.size + b.size) = b := by
  rw [extract_append_ge _ _ _ _ (Nat.le_refl _), Nat.sub_self, Nat.add_sub_cancel_left,
    ByteArray.extract_zero_size]

/-- `codecopy(addr, off, len)` (or `datacopy`) of bytes that all lie inside the code, to memory
    at or past its end: the gap is filled with zeros, then the bytes follow. -/
theorem write_slice_past_end (src dest : ByteArray) (off len addr : Nat) (hl : 0 < len)
    (h : off + len ≤ src.size) (hd : dest.size ≤ addr) :
    src.write off dest addr len
      = dest ++ ffi.ByteArray.zeroesNat (addr - dest.size) ++ src.extract off (off + len) := by
  obtain ⟨⟨ls⟩⟩ := src; obtain ⟨⟨ld⟩⟩ := dest
  simp only [ByteArray.size, List.size_toArray] at h hd
  unfold ByteArray.write
  have hoff : ¬ off ≥ ls.length := by omega
  simp only [ByteArray.size, List.size_toArray, show len ≠ 0 by omega, ite_false, hoff,
    ByteArray.copySlice, ByteArray.extract, ffi.ByteArray.zeroesNat, ByteArray.data_append,
    Array.size_append]
  rw [ByteArray.ext_iff, ← Array.toList_inj]
  have e1 : min len (ls.length - off) = len := by omega
  have e2 : min ld.length (addr + len) = ld.length := by omega
  have e3 : ld.length - (addr + len) = 0 := by omega
  simp [e1, e2, e3, List.take_of_length_le hd, show ld.length + (addr - ld.length) - (addr + len) = 0 by omega,
    show addr - ld.length - (addr + len - ld.length) = 0 by omega]

/-- Reading memory after a prefix `a` reads the rest. -/
theorem readWithPadding_append_ge (a b : ByteArray) (p n : Nat) (hp : a.size ≤ p) :
    (a ++ b).readWithPadding p n = b.readWithPadding (p - a.size) n := by
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  rw [ByteArray.size_append]
  by_cases hq : p ≥ a.size + b.size
  · simp [hq, show p - a.size ≥ b.size by omega]
  · simp only [hq, show ¬ p - a.size ≥ b.size by omega, ite_false]
    have hr : (a ++ b).extract p (p + min n (a.size + b.size))
        = b.extract (p - a.size) (p - a.size + min n b.size) := by
      rw [extract_append_ge _ _ _ _ hp, ByteArray.ext_iff, ← Array.toList_inj, toList_extract,
        toList_extract]
      have hb : b.data.toList.length = b.size := Array.length_toList
      rw [List.take_eq_take_iff]
      simp [hb]
      omega
    rw [hr]

/-- Reading `n > 0` bytes that lie inside a prefix `a` reads `a`. -/
theorem readWithPadding_append_le (a b : ByteArray) (p n : Nat) (hn : 0 < n) (h : p + n ≤ a.size) :
    (a ++ b).readWithPadding p n = a.readWithPadding p n := by
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  rw [ByteArray.size_append]
  simp only [show ¬ p ≥ a.size + b.size by omega, show ¬ p ≥ a.size by omega, ite_false,
    show min n (a.size + b.size) = n by omega, show min n a.size = n by omega,
    extract_append_le _ _ _ _ h]

/-- Reading the whole of `a`. -/
theorem readWithPadding_self (a : ByteArray) (h : a.size < 2 ^ 64) : a.readWithPadding 0 a.size = a := by
  have := readWithPadding_prefix a .empty a.size rfl h
  rwa [ByteArray.append_empty] at this

/-- `mload` makes the active memory cover the word it reads. -/
theorem mload_activeWords (ms : MachineState) (p : UInt256) :
    (ms.mload p).2.activeWords = .ofNat (MachineState.M ms.activeWords.toNat p.toNat 32) := rfl

/-- `mload(p)` inside memory and inside the active words: the word of the 32 bytes from `p`. -/
theorem mload_fst_eq (ms : MachineState) (p : UInt256) (hs : p.toNat < ms.memory.size)
    (hw : ¬ p ≥ ms.activeWords * ⟨32⟩) :
    (ms.mload p).1 = .ofNat (fromByteArrayBigEndian (ms.memory.readWithPadding p.toNat 32)) := by
  show ms.lookupMemory p = _
  unfold MachineState.lookupMemory
  rw [ite_eq_right (not_or.mpr ⟨by omega, hw⟩)]

/-- `mstore(0, v)` on memory that starts with a word replaces it. -/
theorem write_word_head (src b c : ByteArray) (hs : src.size = 32) (hb : b.size = 32) :
    src.write 0 (b ++ c) 0 32 = src ++ c := by
  have h := write_inside src .empty b c 0 hs rfl hb
  simpa only [ByteArray.empty_append] using h

/-- `mstore(32, v)` on memory that starts with two words replaces the second. -/
theorem write_word_second (src a b c : ByteArray) (hs : src.size = 32) (ha : a.size = 32)
    (hb : b.size = 32) :
    src.write 0 (a ++ (b ++ c)) 32 32 = a ++ (src ++ c) := by
  have h := write_inside src a b c 32 hs ha hb
  simpa only [ByteArray.append_assoc] using h

end Ratsol.Yul
