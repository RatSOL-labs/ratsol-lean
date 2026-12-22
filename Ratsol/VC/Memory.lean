import Ratsol.Yul.Memory

/-!
# Memory during symbolic execution

`solc` uses memory in a few fixed ways in the calls of the examples: the free memory pointer
(`mstore(64, 128)` at the start), the slot of a mapping entry (`mstore(0, k)`, `mstore(32, p)`,
`keccak256(0, 64)`), and the return of one word, either at `128` or at the free memory pointer read
back with `mload(64)`. Memory then always holds three words (`Ratsol.Yul.Memory`). The lemmas here let
`vc_simp` follow it without a lemma for each sequence of operations:

* the memory of a state is computed by rewriting: `mstore` writes (`mstore_memory_eq`), `keccak256`
  and `mload` keep it (`keccak256_memory`, `mload_memory`), and the write lemmas keep three words in
  the form `a ++ b ++ c`;
* `mload(64)` reads the third word (`lookupAt_words_64`), once memory is three words and three words
  are active. The active words are a side condition, which `vc_mem_disch` computes;
* `return(p, 32)` right after `mstore(p, v)` past the three words returns `v`
  (`read_write_past_words`).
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

/-- `mload` makes the active memory cover the word read. -/
theorem mload_activeWords (ms : MachineState) (p : UInt256) :
    (ms.mload p).2.activeWords = .ofNat (MachineState.M ms.activeWords.toNat p.toNat 32) := rfl

/-- `mstore(p, v)` past the end of three words, then `return(p, 32)`: the call returns `v`. -/
theorem read_write_past_words (a b c v : UInt256) (p : Nat) (hp : 96 ≤ p) :
    (v.toByteArray.write 0 (a.toByteArray ++ b.toByteArray ++ c.toByteArray) p 32).readWithPadding p 32
      = v.toByteArray := by
  rw [write_past_end _ _ _ (size_toByteArray v) (by rw [size_three_words]; exact hp)]
  exact readWithPadding_append _ _ p
    (by simp [ByteArray.size_append, size_toByteArray, size_zeroesNat]; omega) (size_toByteArray v)

/-- The side conditions of the memory lemmas: computes the active words of a state built by
    `mstore`, `keccak256` and `mload` from a literal state, and decides what is left. -/
syntax "vc_mem_disch" : tactic
macro_rules | `(tactic| vc_mem_disch) => `(tactic| (
  simp (config := { implicitDefEqProofs := false }) only [mstore_activeWords, keccak256_activeWords,
    Ratsol.VC.mload_activeWords, MachineState.M, Ratsol.UInt256.toNat_ofNat, Nat.reduceMod,
    Nat.reducePow, Nat.reduceAdd, Nat.reduceDiv, Nat.max_def, Nat.reduceLeDiff, ↓reduceIte]
  done))

end Ratsol.VC
