import Ratsol.Yul.CodeCopy

/-!
# Memory that starts with three words

`solc` keeps the first two words of memory for computing the slot of a mapping entry, and the free
memory pointer in the third. `Ratsol.Yul.Memory` has the lemmas for memory of exactly these three
words. The lemmas here hold whatever bytes follow them, such as constructor arguments:
`mstore(0, v)` and `mstore(32, v)` replace a word (`write_words_append_0`, `write_words_append_32`), and
`keccak256(0, 64)` hashes the first two (`read_words_append_64`).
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

end Ratsol.Yul
