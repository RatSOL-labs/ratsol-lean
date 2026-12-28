import Ratsol.Yul.WordAt

/-!
# Several return values during symbolic execution

A function that returns several values writes them one after the other and ends with `return(p, 32 * n)`.
`vc_simp` reads such return data as the words it is made of (`returnBytes_words`), each through the writes
to memory (`Ratsol.Yul.WordAt`). The statement of the function asks for values, one after the other,
whose encodings are these bytes:

```
∃ x, x < A ∧ ∃ y, y < B ∧ v ++ w = enc x ++ enc y ∧ Q x y
```

The lemmas here give each value the equation with its own word, next to its bound:

```
∃ x, x < A ∧ v = enc x ∧ ∃ y, y < B ∧ w = enc y ∧ Q x y
```

Each part then has the form of the statement of a function that returns one value, which the lemmas of
`vc_leaf` (`exists_returned_word`) and the queries of `Ratsol.VC.Smt` read.
-/

namespace Ratsol.VC

open EvmYul Ratsol.Yul

/-- The `n` words of memory from `p`, as bytes. -/
def readWords (m : ByteArray) (p : Nat) : Nat → ByteArray
  | 0 => .empty
  | 1 => (wordAt m p).toByteArray
  | n + 2 => (wordAt m p).toByteArray ++ readWords m (p + 32) (n + 1)

theorem readWithPadding_add (m : ByteArray) (p a b : Nat) (h : a + b < 2 ^ 64) :
    m.readWithPadding p (a + b) = m.readWithPadding p a ++ m.readWithPadding (p + a) b := by
  rw [ByteArray.ext_iff, ← Array.toList_inj, ByteArray.data_append, Array.toList_append,
    readWithPadding_toList _ _ _ h, readWithPadding_toList _ _ _ (by omega),
    readWithPadding_toList _ _ _ (by omega), List.range_add, List.map_append, List.map_map]
  simp only [Function.comp_def, Nat.add_assoc]

theorem readWithPadding_words (m : ByteArray) : ∀ (n p : Nat), 32 * (n + 1) < 2 ^ 64 →
    m.readWithPadding p (32 * (n + 1)) = readWords m p (n + 1)
  | 0, p, _ => readWithPadding_word m p
  | n + 1, p, h => by
    rw [show 32 * (n + 1 + 1) = 32 + 32 * (n + 1) by omega, readWithPadding_add _ _ _ _ (by omega),
      readWithPadding_word, readWithPadding_words m n (p + 32) (by omega)]
    rfl

/-- The return data of `return(p, s)`: `s` bytes of the memory `m` from `p`. A name of its own, so that the
    lemmas below rewrite return data only, and not what `keccak256` hashes. -/
def returnBytes (m : ByteArray) (p s : Nat) : ByteArray := m.readWithPadding p s

theorem evmReturn_returnBytes (ms : MachineState) (p s : UInt256) :
    (ms.evmReturn p s).H_return = returnBytes ms.memory p.toNat s.toNat := rfl

/-- Two words or more are the words of memory from `p`. -/
theorem returnBytes_words (m : ByteArray) (p s : Nat) (h : 64 ≤ s ∧ s % 32 = 0 ∧ s < 2 ^ 64) :
    returnBytes m p s = readWords m p (s / 32) := by
  obtain ⟨n, hn⟩ : ∃ n, s / 32 = n + 1 := ⟨s / 32 - 1, by omega⟩
  rw [returnBytes, show s = 32 * (n + 1) by omega, readWithPadding_words _ _ _ (by omega)]
  congr 1
  omega

/-- One word, or nothing. -/
theorem returnBytes_short (m : ByteArray) (p s : Nat) (_ : s < 64) :
    returnBytes m p s = m.readWithPadding p s := rfl

theorem readWords_one (m : ByteArray) (p : Nat) : readWords m p 1 = (wordAt m p).toByteArray := rfl

/-- The first of two words or more. A side condition instead of `n + 2`, since `n` is a literal. -/
theorem readWords_more (m : ByteArray) (p n : Nat) (h : 2 ≤ n) :
    readWords m p n = (wordAt m p).toByteArray ++ readWords m (p + 32) (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rfl

/-- Return data that starts with a word is equal to other such data when the words and the rest are. -/
theorem word_append_inj (v w : UInt256) (a b : ByteArray) :
    (v.toByteArray ++ a = w.toByteArray ++ b) = (v.toByteArray = w.toByteArray ∧ a = b) := by
  refine propext ⟨fun h => ?_, fun ⟨h, h'⟩ => by rw [h, h']⟩
  have hs : v.toByteArray.data.toList.length = w.toByteArray.data.toList.length :=
    (size_toByteArray v).trans (size_toByteArray w).symm
  rw [ByteArray.ext_iff, ← Array.toList_inj, ByteArray.data_append, ByteArray.data_append,
    Array.toList_append, Array.toList_append] at h
  have := List.append_inj h hs
  exact ⟨ByteArray.ext (Array.toList_inj.1 this.1), ByteArray.ext (Array.toList_inj.1 this.2)⟩

/-- Moves the equation of an earlier return value out of the part of the statement about a later one. -/
theorem exists_word_left (v w : UInt256) (B : Nat) (Q : Nat → Prop) :
    (∃ x, x < B ∧ v.toByteArray = w.toByteArray ∧ Q x)
      = (v.toByteArray = w.toByteArray ∧ ∃ x, x < B ∧ Q x) :=
  propext ⟨fun ⟨x, hx, h, hq⟩ => ⟨h, x, hx, hq⟩, fun ⟨h, x, hx, hq⟩ => ⟨x, hx, h, hq⟩⟩

/-- `exists_word_left` where the equation is still in one conjunction with the later ones. -/
theorem exists_word_left_and (v w : UInt256) (B : Nat) (P Q : Nat → Prop) :
    (∃ x, x < B ∧ (v.toByteArray = w.toByteArray ∧ P x) ∧ Q x)
      = (v.toByteArray = w.toByteArray ∧ ∃ x, x < B ∧ P x ∧ Q x) :=
  propext ⟨fun ⟨x, hx, ⟨h, hp⟩, hq⟩ => ⟨h, x, hx, hp, hq⟩,
    fun ⟨h, x, hx, hp, hq⟩ => ⟨x, hx, ⟨h, hp⟩, hq⟩⟩

/-! When `ensures` says that a return value equals another number, `simp` puts that number in its place,
and its bound stands before the equations. The bound goes out of the parts it does not depend on, or
behind the equation. -/

theorem exists_bound_left (a b B : Nat) (Q : Nat → Prop) :
    (∃ x, x < B ∧ a < b ∧ Q x) = (a < b ∧ ∃ x, x < B ∧ Q x) :=
  propext ⟨fun ⟨x, hx, h, hq⟩ => ⟨h, x, hx, hq⟩, fun ⟨h, x, hx, hq⟩ => ⟨x, hx, h, hq⟩⟩

theorem bounds_word (a A b B : Nat) (v w : UInt256) (Q : Prop) :
    (a < A ∧ b < B ∧ v.toByteArray = w.toByteArray ∧ Q)
      = (a < A ∧ v.toByteArray = w.toByteArray ∧ b < B ∧ Q) := by
  simp only [and_left_comm]

theorem bounds_word_and (a A b B : Nat) (v w : UInt256) (P Q : Prop) :
    (a < A ∧ b < B ∧ (v.toByteArray = w.toByteArray ∧ P) ∧ Q)
      = (a < A ∧ v.toByteArray = w.toByteArray ∧ b < B ∧ P ∧ Q) := by
  simp only [and_assoc, and_left_comm]

end Ratsol.VC
