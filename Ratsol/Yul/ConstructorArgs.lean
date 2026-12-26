import Ratsol.Yul.Words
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
two words. The lemmas about that hold with any bytes after the first three words (`Ratsol.Yul.Words`).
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

end Ratsol.Yul
