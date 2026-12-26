import Ratsol.Yul.Words

/-!
# The word at an address, after any writes

`Ratsol.Yul.Memory` and `Ratsol.Yul.Words` follow memory in the forms a mapping slot and the return
of one word leave it in. An array or a `struct` in memory, `abi.encode` and a `string` write several
words, at addresses in any order, and copy bytes. The lemmas here hold for memory of any form:

- `byteAt m i` is byte `i` of `m`, 0 past its end, and `byteAt_write` gives it after any write or
  copy;
- `wordAt m p` is the word that `mload(p)` reads. After a write or a copy it is the word at `p`
  before it if the two do not overlap (`wordAt_write_of_disjoint`), and after `mstore(q, v)`, with
  `p` and `q` a multiple of 32 apart, it is `v` if they are equal and the word before otherwise
  (`wordAt_write_word`). `p` may be symbolic, such as the address of `values[i]`.
-/

namespace Ratsol.Yul

open EvmYul

/-- Byte `i` of `m`, 0 past its end. -/
def byteAt (m : ByteArray) (i : Nat) : UInt8 := m.data.toList.getD i 0

theorem byteAt_of_size_le {m : ByteArray} {i : Nat} (h : m.size ≤ i) : byteAt m i = 0 := by
  have hl : m.data.toList.length = m.size := Array.length_toList
  rw [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem byteAt_append (a b : ByteArray) (i : Nat) :
    byteAt (a ++ b) i = if i < a.size then byteAt a i else byteAt b (i - a.size) := by
  have hl : a.data.toList.length = a.size := Array.length_toList
  simp only [byteAt, ByteArray.data_append, Array.toList_append, List.getD_eq_getElem?_getD,
    List.getElem?_append, hl]
  split <;> rfl

theorem byteAt_zeroesNat (n i : Nat) : byteAt (ffi.ByteArray.zeroesNat n) i = 0 := by
  simp only [byteAt, ffi.ByteArray.zeroesNat, Array.toList_replicate, List.getD_eq_getElem?_getD,
    List.getElem?_replicate]
  split <;> rfl

/-- The bytes `readWithPadding` reads. -/
theorem readWithPadding_toList (m : ByteArray) (p n : Nat) (hn : n < 2 ^ 64) :
    (m.readWithPadding p n).data.toList = (List.range n).map fun i => byteAt m (p + i) := by
  have hl : m.data.toList.length = m.size := Array.length_toList
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  rw [ite_eq_right (by omega)]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  split
  · next h =>
    by_cases hi : i < n
    · simp [ffi.ByteArray.zeroesNat, hi, byteAt_of_size_le (show m.size ≤ p + i by omega)]
    · simp [ffi.ByteArray.zeroesNat, hi]
  · next h =>
    simp only [ByteArray.data_append, Array.toList_append, toList_extract, ByteArray.size_extract,
      ffi.ByteArray.zeroesNat, Array.toList_replicate, List.getElem?_append, List.length_take,
      List.length_drop, hl, List.getElem?_take, List.getElem?_drop, List.getElem?_replicate, byteAt,
      List.getD_eq_getElem?_getD]
    by_cases hi : i < n
    · by_cases hm : p + i < m.size
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        simp [hi, Array.getElem?_eq_getElem (show p + i < m.data.size from hm)]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        simp [hi, Array.getElem?_eq_none (show m.data.size ≤ p + i by exact Nat.le_of_not_lt hm)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp [hi]

/-- A byte after `copySlice` to an address inside `dest` or at its end: the source ends the bytes
    copied. -/
theorem byteAt_copySlice (src dest : ByteArray) (s q n i : Nat) (hq : q ≤ dest.size) :
    byteAt (src.copySlice s dest q n) i
      = if q ≤ i ∧ i < q + min n (src.size - s) then byteAt src (s + (i - q)) else byteAt dest i := by
  have hl : dest.data.toList.length = dest.size := Array.length_toList
  have hs : src.data.toList.length = src.size := Array.length_toList
  have hs' : src.data.size = src.size := rfl
  have hl' : dest.data.size = dest.size := rfl
  simp only [byteAt, ByteArray.copySlice, Array.toList_append, Array.toList_extract,
    List.extract_eq_take_drop, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append,
    List.length_take, List.length_drop, List.getElem?_take, List.getElem?_drop, hl, hs, hl', hs']
  by_cases h1 : i < q
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), Nat.zero_add]
  by_cases h2 : i < q + min n (src.size - s)
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), show i - min (q - 0) (dest.size - 0) = i - q by omega]
  · rw [ite_eq_right (by omega)]
    by_cases h3 : i < dest.size
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      congr 2
      omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), List.getElem?_eq_none (by omega)]

/-- A byte after a write or a copy of `len` bytes to `q`: the source's byte inside the range written
    (0 past the end of the source), the byte before it elsewhere. -/
theorem byteAt_write (src m : ByteArray) (s q len i : Nat) :
    byteAt (src.write s m q len) i
      = if q ≤ i ∧ i < q + len then byteAt src (s + (i - q)) else byteAt m i := by
  unfold ByteArray.write
  by_cases h0 : len = 0
  · rw [ite_eq_left h0, ite_eq_right (by omega)]
  rw [ite_eq_right h0]
  by_cases hs : s ≥ src.size
  · rw [ite_eq_left hs]
    dsimp only
    rw [byteAt_copySlice _ _ _ _ _ _ (by omega), size_zeroesNat, byteAt_zeroesNat]
    by_cases h1 : q ≤ i ∧ i < q + len
    · rw [ite_eq_left h1, byteAt_of_size_le (show src.size ≤ s + (i - q) by omega)]
      by_cases hm : m.size ≤ i
      · rw [byteAt_of_size_le hm]; split <;> rfl
      · rw [ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases hm : m.size ≤ i
      · rw [byteAt_of_size_le hm]; split <;> rfl
      · rw [ite_eq_right (by omega)]
  · rw [ite_eq_right hs]
    dsimp only
    rw [byteAt_copySlice _ _ _ _ _ _ (by rw [ByteArray.size_append, size_zeroesNat]; omega),
      ByteArray.size_append, size_zeroesNat, byteAt_append, byteAt_append, byteAt_zeroesNat,
      byteAt_zeroesNat]
    by_cases h1 : q ≤ i ∧ i < q + len
    · rw [ite_eq_left h1]
      by_cases h2 : s + (i - q) < src.size
      · rw [ite_eq_left (by omega), ite_eq_left h2]
      · rw [byteAt_of_size_le (Nat.le_of_not_lt h2), ite_eq_right h2]
        by_cases hm : m.size ≤ i
        · rw [ite_eq_right (show ¬ i < m.size by omega)]; split <;> rfl
        · rw [ite_eq_left (by omega)]
    · rw [ite_eq_right h1, ite_eq_right (by omega)]
      by_cases hm : m.size ≤ i
      · rw [ite_eq_right (by omega), byteAt_of_size_le hm]
      · rw [ite_eq_left (by omega)]

/-! ## Words -/

/-- The word that `mload(p)` reads from memory `m`, once the active words cover it. -/
def wordAt (m : ByteArray) (p : Nat) : UInt256 :=
  .ofNat (fromByteArrayBigEndian (m.readWithPadding p 32))

/-- Words with the same bytes are equal. -/
theorem wordAt_congr {m m' : ByteArray} {p p' : Nat}
    (h : ∀ i < 32, byteAt m (p + i) = byteAt m' (p' + i)) : wordAt m p = wordAt m' p' := by
  have : m.readWithPadding p 32 = m'.readWithPadding p' 32 := by
    rw [ByteArray.ext_iff, ← Array.toList_inj, readWithPadding_toList _ _ _ (by decide),
      readWithPadding_toList _ _ _ (by decide)]
    exact List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
  rw [wordAt, wordAt, this]

/-- The word a word's bytes start with. -/
theorem wordAt_toByteArray (v : UInt256) : wordAt v.toByteArray 0 = v := by
  have h := readWithPadding_self v.toByteArray (by rw [size_toByteArray]; decide)
  rw [size_toByteArray] at h
  rw [wordAt, h, fromByteArrayBigEndian_toByteArray]

/-- The 32 bytes from `p` are the bytes of the word at `p`. -/
theorem readWithPadding_word (m : ByteArray) (p : Nat) :
    m.readWithPadding p 32 = (wordAt m p).toByteArray := by
  have hl : (m.readWithPadding p 32).data.toList.length = 32 := by
    rw [readWithPadding_toList _ _ _ (by decide), List.length_map, List.length_range]
  have hlt := Ratsol.Abi.fromBytes'_lt (m.readWithPadding p 32).data.toList.reverse
  rw [List.length_reverse, hl] at hlt
  have hv : (wordAt m p).toNat = fromBytes' (m.readWithPadding p 32).data.toList.reverse := by
    rw [wordAt, fromByteArrayBigEndian, fromBytesBigEndian, Function.comp_apply, toList_eq_data,
      Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [ByteArray.ext_iff, ← Array.toList_inj, toByteArray_toList_beBytes, hv]
  have := Ratsol.Abi.fromBytes'_inj (m.readWithPadding p 32).data.toList.reverse
    (Ratsol.Abi.beBytes 32 (fromBytes' (m.readWithPadding p 32).data.toList.reverse)).reverse
    (by rw [List.length_reverse, List.length_reverse, hl, Ratsol.Abi.length_beBytes])
    (by rw [Ratsol.Abi.fromBytes'_reverse_beBytes, Nat.mod_eq_of_lt]; exact hlt)
  exact List.reverse_inj.1 this

/-- Past the end of memory every word is 0. -/
theorem wordAt_of_size_le {m : ByteArray} {p : Nat} (h : m.size ≤ p) : wordAt m p = .ofNat 0 := by
  rw [← wordAt_toByteArray (.ofNat 0), toByteArray_zero]
  apply wordAt_congr
  intro i _
  rw [byteAt_of_size_le (by omega), byteAt_zeroesNat]

/-- Empty memory, as a call starts with it. -/
theorem wordAt_mk_nil (p : Nat) : wordAt (.mk #[]) p = .ofNat 0 := wordAt_of_size_le (Nat.zero_le p)

/-- `wordAt_mk_nil` for `ByteArray.empty`, which stands for no bytes past the first three words. -/
theorem wordAt_empty (p : Nat) : wordAt .empty p = .ofNat 0 := wordAt_mk_nil p

/-- A write or a copy that does not reach the word at `p` leaves it. -/
theorem wordAt_write_of_disjoint (src m : ByteArray) (s q len p : Nat)
    (h : p + 32 ≤ q ∨ q + len ≤ p) : wordAt (src.write s m q len) p = wordAt m p := by
  apply wordAt_congr
  intro i _
  rw [byteAt_write, ite_eq_right (by omega)]

/-- A word inside the bytes a copy writes is a word of its source. -/
theorem wordAt_write_inside (src m : ByteArray) (s q len p : Nat) (hq : q ≤ p)
    (hp : p + 32 ≤ q + len) : wordAt (src.write s m q len) p = wordAt src (s + (p - q)) := by
  apply wordAt_congr
  intro i _
  rw [byteAt_write, ite_eq_left (by omega)]
  congr 1
  omega

/-- The word at `p` after `mstore(q, v)`, when `p` and `q` are a multiple of 32 apart: `v` if they are
    equal, the word before it otherwise. -/
theorem wordAt_write_word (v : UInt256) (m : ByteArray) (p q : Nat) (h : p % 32 = q % 32) :
    wordAt (v.toByteArray.write 0 m q 32) p = if p = q then v else wordAt m p := by
  split
  · next he =>
    rw [wordAt_write_inside _ _ _ _ _ _ (by omega) (by omega), he, Nat.sub_self]
    exact wordAt_toByteArray v
  · exact wordAt_write_of_disjoint _ _ _ _ _ _ (by omega)

/-- A word after a prefix is a word of the rest. -/
theorem wordAt_append_ge (a b : ByteArray) (p : Nat) (h : a.size ≤ p) :
    wordAt (a ++ b) p = wordAt b (p - a.size) := by
  rw [wordAt, wordAt, readWithPadding_append_ge _ _ _ _ h]

/-- A word inside a prefix is a word of the prefix. -/
theorem wordAt_append_le (a b : ByteArray) (p : Nat) (h : p + 32 ≤ a.size) :
    wordAt (a ++ b) p = wordAt a p := by
  rw [wordAt, wordAt, readWithPadding_append_le _ _ _ _ (by decide) h]

/-! ## Memory that starts with three words -/

/-- The first of three words. -/
theorem wordAt_words_0 (a b c : UInt256) :
    wordAt (a.toByteArray ++ b.toByteArray ++ c.toByteArray) 0 = a := by
  rw [ByteArray.append_assoc, wordAt_append_le _ _ _ (by rw [size_toByteArray]), wordAt_toByteArray]

/-- The second of three words. -/
theorem wordAt_words_32 (a b c : UInt256) :
    wordAt (a.toByteArray ++ b.toByteArray ++ c.toByteArray) 32 = b := by
  rw [ByteArray.append_assoc, wordAt_append_ge _ _ _ (by rw [size_toByteArray]), size_toByteArray,
    wordAt_append_le _ _ _ (by rw [size_toByteArray]), wordAt_toByteArray]

/-- The third of three words. -/
theorem wordAt_words_64 (a b c : UInt256) :
    wordAt (a.toByteArray ++ b.toByteArray ++ c.toByteArray) 64 = c := by
  have h : (a.toByteArray ++ b.toByteArray).size = 64 := by
    rw [ByteArray.size_append, size_toByteArray, size_toByteArray]
  rw [wordAt_append_ge _ _ _ (by rw [h]), h, wordAt_toByteArray]

/-- One of the first three words, whatever follows them. -/
theorem wordAt_words_append_le (a b c : UInt256) (rest : ByteArray) (p : Nat) (h : p ≤ 64) :
    wordAt (a.toByteArray ++ b.toByteArray ++ c.toByteArray ++ rest) p
      = wordAt (a.toByteArray ++ b.toByteArray ++ c.toByteArray) p :=
  wordAt_append_le _ _ _ (by rw [size_three_words]; omega)

/-- A word past the first three. -/
theorem wordAt_words_append_ge (a b c : UInt256) (rest : ByteArray) (p : Nat) (h : 96 ≤ p) :
    wordAt (a.toByteArray ++ b.toByteArray ++ c.toByteArray ++ rest) p = wordAt rest (p - 96) := by
  rw [wordAt_append_ge _ _ _ (by rw [size_three_words]; exact h), size_three_words]

/-- Past exactly three words every word is 0. -/
theorem wordAt_words_ge (a b c : UInt256) (p : Nat) (h : 96 ≤ p) :
    wordAt (a.toByteArray ++ b.toByteArray ++ c.toByteArray) p = .ofNat 0 :=
  wordAt_of_size_le (by rw [size_three_words]; exact h)

/-- `wordAt_write_word` for a word written past the first three. -/
theorem wordAt_writeWord (v : UInt256) (rest : ByteArray) (p q : Nat) (h : p % 32 = q % 32) :
    wordAt (writeWord v rest q) p = if p = q then v else wordAt rest p :=
  wordAt_write_word v rest p q h

/-- `wordAt_write_of_disjoint` for a word written past the first three. -/
theorem wordAt_writeWord_of_disjoint (v : UInt256) (rest : ByteArray) (p q : Nat)
    (h : p + 32 ≤ q ∨ q + 32 ≤ p) : wordAt (writeWord v rest q) p = wordAt rest p :=
  wordAt_write_of_disjoint _ _ _ _ _ _ h

end Ratsol.Yul
