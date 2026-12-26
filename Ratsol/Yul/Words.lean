import Ratsol.Yul.CodeCopy

/-!
# Memory that starts with three words

`solc` keeps the first two words of memory for computing the slot of a mapping entry, and the free
memory pointer in the third. `Ratsol.Yul.Memory` has the lemmas for memory of exactly these three
words. The lemmas here hold whatever bytes follow them, such as constructor arguments or the data of
an event:

- `mstore(0, v)` and `mstore(32, v)` replace a word (`write_words_append_0`, `write_words_append_32`),
  and `keccak256(0, 64)` hashes the first two (`read_words_append_64`);
- `mstore(p, v)` past the three words changes only the bytes after them (`write_past_words`,
  `write_past_words_append`), which become a `writeWord`, and the word is read back at `p`
  (`read_writeWord`).
-/

namespace Ratsol.Yul

open EvmYul

/-- `mstore(0, v)` when memory starts with three words replaces the first, whatever follows them. -/
theorem write_words_append_0 (v a b c : UInt256) (rest : ByteArray) :
    v.toByteArray.write 0 (a.toByteArray ++ b.toByteArray ++ c.toByteArray ++ rest) 0 32
      = v.toByteArray ++ b.toByteArray ++ c.toByteArray ++ rest := by
  simp only [ByteArray.append_assoc]
  exact write_word_head _ _ _ (size_toByteArray v) (size_toByteArray a)

/-- `mstore(32, v)` when memory starts with three words replaces the second, whatever follows
    them. -/
theorem write_words_append_32 (v a b c : UInt256) (rest : ByteArray) :
    v.toByteArray.write 0 (a.toByteArray ++ b.toByteArray ++ c.toByteArray ++ rest) 32 32
      = a.toByteArray ++ v.toByteArray ++ c.toByteArray ++ rest := by
  simp only [ByteArray.append_assoc]
  exact write_word_second _ _ _ _ (size_toByteArray v) (size_toByteArray a) (size_toByteArray b)

/-- `keccak256(0, 64)` when memory starts with three words hashes the first two, whatever follows
    them. -/
theorem read_words_append_64 (a b c : UInt256) (rest : ByteArray) :
    (a.toByteArray ++ b.toByteArray ++ c.toByteArray ++ rest).readWithPadding 0 64
      = a.toByteArray ++ b.toByteArray := by
  rw [ByteArray.append_assoc]
  exact readWithPadding_prefix _ _ 64
    (by rw [ByteArray.size_append, size_toByteArray, size_toByteArray]) (by decide)

/-! ## Writes past the three words -/

/-- The bytes `rest` with the 32 bytes of `v` written at `q`. It has a name of its own so that the
    lemmas on `ByteArray.write`, which are about all of memory, do not rewrite it. -/
def writeWord (v : UInt256) (rest : ByteArray) (q : Nat) : ByteArray :=
  v.toByteArray.write 0 rest q 32

/-- `mstore(p, v)` past three words changes only the bytes after them. -/
theorem write_past_words_append (v a b c : UInt256) (rest : ByteArray) (p : Nat) (hp : 96 ≤ p) :
    v.toByteArray.write 0 (a.toByteArray ++ b.toByteArray ++ c.toByteArray ++ rest) p 32
      = a.toByteArray ++ b.toByteArray ++ c.toByteArray ++ writeWord v rest (p - 96) := by
  have hs := size_three_words a b c
  generalize a.toByteArray ++ b.toByteArray ++ c.toByteArray = w at hs
  have hl : w.data.toList.length = 96 := by rw [Array.length_toList]; exact hs
  unfold writeWord
  rw [ByteArray.ext_iff, ← Array.toList_inj, ByteArray.data_append, Array.toList_append,
    write_word_toList _ _ _ (size_toByteArray v), write_word_toList _ _ _ (size_toByteArray v),
    ByteArray.size_append, hs, ByteArray.data_append, Array.toList_append,
    List.append_assoc w.data.toList, List.take_append (l₁ := w.data.toList),
    List.drop_append (l₁ := w.data.toList), List.take_of_length_le (l := w.data.toList) (by omega),
    List.drop_eq_nil_of_le (as := w.data.toList) (by omega), hl, show p - (96 + rest.size) = p - 96 - rest.size by omega,
    show p + 32 - 96 = p - 96 + 32 by omega]
  simp only [List.nil_append, List.append_assoc]

/-- `mstore(p, v)` past three words that nothing follows. -/
theorem write_past_words (v a b c : UInt256) (p : Nat) (hp : 96 ≤ p) :
    v.toByteArray.write 0 (a.toByteArray ++ b.toByteArray ++ c.toByteArray) p 32
      = a.toByteArray ++ b.toByteArray ++ c.toByteArray ++ writeWord v .empty (p - 96) := by
  have h := write_past_words_append v a b c .empty p hp
  rwa [ByteArray.append_empty] at h

/-- Reading the 32 bytes at `p`, right after `mstore(p, v)` past three words, gives `v`. -/
theorem read_writeWord (v a b c : UInt256) (rest : ByteArray) (p q : Nat) (hp : p = 96 + q) :
    (a.toByteArray ++ b.toByteArray ++ c.toByteArray ++ writeWord v rest q).readWithPadding p 32
      = v.toByteArray := by
  have hs := size_three_words a b c
  rw [readWithPadding_append_ge _ _ _ _ (by omega), hs, show p - 96 = q by omega]
  -- the bytes before `q`, the word, and the bytes after it
  have hw : writeWord v rest q
      = ⟨((rest.data.toList ++ List.replicate (q - rest.size) 0).take q).toArray⟩ ++ v.toByteArray
        ++ ⟨((rest.data.toList ++ List.replicate (q - rest.size) 0).drop (q + 32)).toArray⟩ := by
    rw [ByteArray.ext_iff, ← Array.toList_inj]
    simp only [writeWord, write_word_toList _ _ _ (size_toByteArray v), ByteArray.data_append,
      Array.toList_append]
  have hq : (ByteArray.mk ((rest.data.toList ++ List.replicate (q - rest.size) 0).take q).toArray).size
      = q := by
    have hl : rest.data.toList.length = rest.size := Array.length_toList
    simp only [ByteArray.size, List.size_toArray, List.length_take, List.length_append,
      List.length_replicate] at hl ⊢
    omega
  rw [hw, readWithPadding_append_le _ _ _ _ (by decide)
      (by rw [ByteArray.size_append, hq, size_toByteArray]),
    readWithPadding_append _ _ _ hq (size_toByteArray v)]

end Ratsol.Yul
