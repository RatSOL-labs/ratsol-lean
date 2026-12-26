import Ratsol.VC.Omega
import Ratsol.Yul.WordAt

/-!
# Memory during symbolic execution

`solc` uses memory in a few fixed ways in the calls of the examples: the free memory pointer
(`mstore(64, 128)` at the start), the slot of a mapping entry (`mstore(0, k)`, `mstore(32, p)`,
`keccak256(0, 64)`), and the return of one word, either at `128` or at the free memory pointer read
back with `mload(64)`. Memory then always starts with three words, and what is written past them, such
as the data of an event, stays there (`Ratsol.Yul.Words`). The lemmas here let `vc_simp` follow it
without a lemma for each sequence of operations:

* the memory of a state is computed by rewriting: `mstore` writes (`mstore_memory_eq`), `keccak256`
  and `mload` keep it (`keccak256_memory`, `mload_memory`), and the write lemmas keep it in the form
  `a ++ b ++ c`, or `a ++ b ++ c ++ rest` once something is written past the three words;
* `mload(64)` reads the third word (`lookupAt_words_64`, `lookupAt_words_append_64`), once at least
  three words are active. The active words are a side condition, which `vc_mem_disch` computes;
* `return(p, 32)` right after `mstore(p, v)` past the three words returns `v` (`read_writeWord`);
* any other `mload(p)` is `wordAt mem p` (`lookupAt_eq_wordAt`), which the lemmas of
  `Ratsol.Yul.WordAt` read through the writes, in whatever order they were made: the elements of an
  array, the fields of a `struct`, the words of `abi.encode`. `p` need not be a literal.
-/

namespace Ratsol.VC

open EvmYul Ratsol.Yul

/-- `lookupMemory` as a function of the memory and the active words, so that the two can be
    rewritten where `mload` reads them. -/
def lookupAt (mem : ByteArray) (activeWords addr : UInt256) : UInt256 :=
  if addr.toNat ≥ mem.size ∨ addr ≥ activeWords * ⟨32⟩ then ⟨0⟩ else
    .ofNat (fromByteArrayBigEndian (mem.readWithPadding addr.toNat 32))

theorem lookupMemory_eq_lookupAt (ms : MachineState) (addr : UInt256) :
    ms.lookupMemory addr = lookupAt ms.memory ms.activeWords addr := rfl

/-- `mload(64)` on three words, with three active words, reads the third. -/
theorem lookupAt_words_64 (a b c aw : UInt256) (haw : aw = .ofNat 3) :
    lookupAt (a.toByteArray ++ b.toByteArray ++ c.toByteArray) aw (.ofNat 64) = c :=
  lookupMemory_word2 { (default : MachineState) with
      memory := a.toByteArray ++ b.toByteArray ++ c.toByteArray, activeWords := aw } a b c rfl haw

/-- `mload(q)` inside memory and inside the active words reads the 32 bytes from `q`. The bound on
    the active words says that their size in bytes does not wrap around. -/
theorem lookupAt_eq {mem : ByteArray} {aw : UInt256} {q : Nat} (hs : q < mem.size)
    (hw : q / 32 + 1 ≤ aw.toNat) (hw' : aw.toNat ≤ 2 ^ 250) :
    lookupAt mem aw (.ofNat q) = .ofNat (fromByteArrayBigEndian (mem.readWithPadding q 32)) := by
  have hq : (UInt256.ofNat q).toNat = q := by
    rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmul : (aw * ⟨32⟩).toNat = aw.toNat * 32 := by
    show (aw.toNat * 32) % 2 ^ 256 = _
    exact Nat.mod_eq_of_lt (by omega)
  have hle : ¬ UInt256.ofNat q ≥ aw * ⟨32⟩ := by
    show ¬ (aw * ⟨32⟩).toNat ≤ (UInt256.ofNat q).toNat
    omega
  unfold lookupAt
  rw [hq, ite_eq_right (not_or.mpr ⟨by omega, hle⟩)]

/-- `mload(64)` when memory starts with three words reads the third, whatever follows them. -/
theorem lookupAt_words_append_64 (a b c aw : UInt256) (rest : ByteArray)
    (hw : 3 ≤ aw.toNat) (hw' : aw.toNat ≤ 2 ^ 250) :
    lookupAt (a.toByteArray ++ b.toByteArray ++ c.toByteArray ++ rest) aw (.ofNat 64) = c := by
  rw [lookupAt_eq (by rw [ByteArray.size_append, size_three_words]; omega) hw hw',
    readWithPadding_append_le _ _ _ _ (by decide) (by rw [size_three_words]),
    readWithPadding_append _ _ _ (by simp [ByteArray.size_append, size_toByteArray])
      (size_toByteArray _),
    fromByteArrayBigEndian_toByteArray]

/-- `mload(p)` inside the active words reads the word at `p` (`Ratsol.Yul.wordAt`), which is 0 past the
    end of memory. The bound on the active words says that their size in bytes does not wrap
    around. -/
theorem lookupAt_eq_wordAt (mem : ByteArray) (aw : UInt256) (p : Nat)
    (h : p < aw.toNat * 32 ∧ aw.toNat ≤ 2 ^ 250) : lookupAt mem aw (.ofNat p) = wordAt mem p := by
  by_cases hs : p < mem.size
  · exact lookupAt_eq hs (by omega) h.2
  · have hp : (UInt256.ofNat p).toNat = p := by
      rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [lookupAt, ite_eq_left (.inl (by omega)), wordAt_of_size_le (Nat.le_of_not_lt hs)]
    rfl

/-- The bytes hashed for the slot of a mapping entry, in memory of any form. -/
theorem read_two_words (m : ByteArray) :
    m.readWithPadding 0 64 = (wordAt m 0).toByteArray ++ (wordAt m 32).toByteArray := by
  rw [← readWithPadding_word, ← readWithPadding_word, ByteArray.ext_iff, ← Array.toList_inj,
    ByteArray.data_append, Array.toList_append, readWithPadding_toList _ _ _ (by decide),
    readWithPadding_toList _ _ _ (by decide), readWithPadding_toList _ _ _ (by decide),
    show 64 = 32 + 32 from rfl, List.range_add, List.map_append, List.map_map]
  simp only [Function.comp_def, Nat.zero_add]

/-- `mload` makes the active memory cover the word read. -/
theorem mload_activeWords (ms : MachineState) (p : UInt256) :
    (ms.mload p).2.activeWords = .ofNat (MachineState.M ms.activeWords.toNat p.toNat 32) := rfl

/-- Computes the active words of a state built by the memory operations from a literal state. -/
syntax "vc_active_words" : tactic
macro_rules | `(tactic| vc_active_words) => `(tactic|
  simp (config := { implicitDefEqProofs := false }) only [mstore_activeWords, keccak256_activeWords,
    Ratsol.VC.mload_activeWords,
    MachineState.M, Ratsol.UInt256.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.reduceAdd,
    Nat.reduceMul, Nat.reduceDiv, Nat.max_def, Nat.reduceLeDiff, Nat.reduceLT, and_self,
    and_true, ↓reduceIte])

/-- The side conditions of the memory lemmas: computes the active words and decides what is left. -/
syntax "vc_mem_disch" : tactic
macro_rules | `(tactic| vc_mem_disch) => `(tactic| (vc_active_words; done))

/-- Fails unless the goal is about active words. -/
elab "guard_active_words" : tactic => do
  let t ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  if (t.find? (·.isConstOf ``MachineState.activeWords)).isNone then
    Lean.throwError "the goal is not about active words"

/-- `vc_mem_disch` for an address that is not a literal, such as that of `values[i]`: what is left is
    arithmetic with the context. Fails at once on a goal about anything else, which `vc_omega` has
    already tried. -/
syntax "vc_mem_omega" : tactic
macro_rules | `(tactic| vc_mem_omega) => `(tactic| (guard_active_words; vc_active_words; vc_omega))

end Ratsol.VC
