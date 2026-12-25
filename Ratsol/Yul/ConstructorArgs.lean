import Ratsol.Yul.CodeCopy
import Ratsol.Yul.Deploy

/-!
# Constructor arguments in memory

A constructor with parameters finds its arguments after the creation bytecode: `solc` sets the free
memory pointer and copies them to the free memory `p` with `codecopy(p, datasize(creation), argSize)`.
The lemmas here follow that for arguments of value types (`abiWords`), whatever the size of the
bytecode and the number of arguments:

- `size_append_abiWords`: the size of the code, which `codesize()` reads;
- `write_abiWords`: memory after the copy is the three words that were there, zeros up to `p`, then
  the arguments;
- `readWithPadding_abiWords`: word `i` of the arguments is argument `i`.

`Ratsol.VC.ConstructorArgs` reads them back with `mload`.

The arguments stay in memory while the constructor computes the slot of a mapping entry in the first
two words. The lemmas about that on memory of exactly three words (`Ratsol.Yul.Memory`) hold with any
bytes after them: `write_words_append_0`, `write_words_append_32` and `read_words_append_64`.
-/

namespace Ratsol.Yul

open EvmYul

/-- Each argument takes one word. -/
theorem size_abiWords : ∀ args : List Nat, (abiWords args).size = 32 * args.length
  | [] => rfl
  | x :: xs => by
    rw [abiWords_cons, ByteArray.size_append, size_toByteArray, size_abiWords xs, List.length_cons]
    omega

/-- The size of the code a deployment runs: the creation bytecode, then the arguments. -/
theorem size_append_abiWords (creation : ByteArray) (args : List Nat) :
    (creation ++ abiWords args).size = creation.size + 32 * args.length := by
  rw [ByteArray.size_append, size_abiWords]

/-- Word `i` of the encoded arguments is argument `i`. -/
theorem readWithPadding_abiWords : ∀ (args : List Nat) (i : Nat) (h : i < args.length),
    (abiWords args).readWithPadding (32 * i) 32 = (UInt256.ofNat args[i]).toByteArray
  | x :: xs, 0, _ => by
    rw [abiWords_cons]
    exact readWithPadding_prefix _ _ 32 (size_toByteArray _) (by decide)
  | x :: xs, i + 1, h => by
    rw [abiWords_cons, readWithPadding_append_ge _ _ _ _ (by rw [size_toByteArray]; omega),
      size_toByteArray, show 32 * (i + 1) - 32 = 32 * i by omega]
    exact readWithPadding_abiWords xs i (Nat.lt_of_succ_lt_succ h)

/-- `codecopy(p, datasize(creation), argSize)` on memory of three words, past their end. -/
theorem write_abiWords (creation : ByteArray) (args : List Nat) (hargs : args ≠ [])
    (a b c : UInt256) (p : Nat) (hp : 96 ≤ p) :
    (creation ++ abiWords args).write creation.size
        (a.toByteArray ++ b.toByteArray ++ c.toByteArray) p (32 * args.length)
      = a.toByteArray ++ b.toByteArray ++ c.toByteArray
        ++ (ffi.ByteArray.zeroesNat (p - 96) ++ abiWords args) := by
  have hlen : 0 < args.length := List.length_pos_iff.2 hargs
  rw [write_slice_past_end _ _ _ _ _ (by omega) (by rw [size_append_abiWords])
      (by rw [size_three_words]; exact hp),
    size_three_words, ← size_abiWords, extract_append_right, ByteArray.append_assoc]

/-! ## The slot of a mapping entry, with the arguments in memory -/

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
