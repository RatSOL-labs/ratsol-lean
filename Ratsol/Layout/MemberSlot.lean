import Ratsol.Layout.Mapping

/-!
# Storage layout: structs in mappings

The value of `m[k]`, for a mapping `m` to a struct declared at slot `p`, starts at the slot
`mappingSlot p k` of any other `m[k]`, and its members follow from there on, as `structLayout` places
them: a member in the `i`-th slot of the struct is at `mappingSlot p k + i` (`memberSlot`). `solc`'s Yul
computes it as `add(keccak256(0, 64), i)`.

`MappingSlotsInjective n` is about the first slot only. Proofs about the others need the same to hold of
them: the slots of the members of two entries are different, and none is a static slot. `solc` relies on
it too. As for the first slot, that is a hypothesis of each theorem that uses it and not an axiom:
`MemberSlotsInjective n w`, where `w` is the most slots a struct in one of the contract's mappings
takes. A theorem about a contract without such a struct does not have it.

`memberSlots_satisfiable` proves that some function has this property and `SlotsInjective` at once, so
the hypotheses do not contradict each other by their form.
-/

namespace Ratsol.Layout

open EvmYul

/-- The `i`-th slot of `m[k]` for a mapping `m` at slot `p`, counted from 0. -/
def memberSlot (p k : UInt256) (i : Nat) : UInt256 := (mappingSlot p k).add (.ofNat i)

/-- `MemberSlotsInjective` for a slot function `f`:
1. different triples of mapping slot, address key and position give different slots;
2. none of these slots is below `n`, so none is the slot of a state variable. -/
def MembersInjective (f : UInt256 → UInt256 → UInt256) (n w : Nat) : Prop :=
  (∀ (p₁ p₂ k₁ k₂ : UInt256) (i₁ i₂ : Nat), p₁.toNat < n → p₂.toNat < n → k₁.toNat < 2 ^ 160 →
    k₂.toNat < 2 ^ 160 → i₁ < w → i₂ < w → (f p₁ k₁).add (.ofNat i₁) = (f p₂ k₂).add (.ofNat i₂) →
      p₁ = p₂ ∧ k₁ = k₂ ∧ i₁ = i₂) ∧
  (∀ (p k : UInt256) (i : Nat), p.toNat < n → k.toNat < 2 ^ 160 → i < w →
    n ≤ ((f p k).add (.ofNat i)).toNat)

/-- What Ratsol assumes about keccak256, besides `MappingSlotsInjective n`, for a contract with `n`
static slots and mappings to structs of at most `w` slots. -/
abbrev MemberSlotsInjective (n w : Nat) : Prop := MembersInjective mappingSlot n w

theorem toNat_add (a b : UInt256) : (a.add b).toNat = (a.toNat + b.toNat) % 2 ^ 256 := by
  rw [← Ratsol.UInt256.ofNat_toNat a, ← Ratsol.UInt256.ofNat_toNat b, Ratsol.UInt256.add_ofNat]
  simp only [Ratsol.UInt256.toNat_ofNat, Nat.mod_mod, ← Nat.add_mod]

theorem add_ofNat_zero (a : UInt256) : a.add (.ofNat 0) = a := by
  apply Ratsol.UInt256.ext'
  have := toNat_add a (.ofNat 0)
  rw [Ratsol.UInt256.toNat_ofNat, Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt (Ratsol.UInt256.toNat_lt a)]
    at this
  exact this

/-- The slot where the struct starts is that of the entry. -/
theorem memberSlot_zero (p k : UInt256) : memberSlot p k 0 = mappingSlot p k := add_ofNat_zero _

/-- The hypotheses are not contradictory: some function is collision-free in both senses. -/
theorem memberSlots_satisfiable (n w : Nat) (hw : 0 < w) (hn : n * w ≤ 2 ^ 95) :
    ∃ f, SlotsInjective f n ∧ MembersInjective f n w := by
  -- the entries take blocks of `w` slots, one after the other, from slot `n * w` on
  obtain ⟨b, hb⟩ : ∃ b : UInt256 → UInt256 → Nat, ∀ p k, b p k = n + k.toNat * n + p.toNat :=
    ⟨_, fun _ _ => rfl⟩
  have binj : ∀ p₁ p₂ k₁ k₂ : UInt256, p₁.toNat < n → p₂.toNat < n → b p₁ k₁ = b p₂ k₂ →
      p₁ = p₂ ∧ k₁ = k₂ := by
    intro p₁ p₂ k₁ k₂ hp₁ hp₂ h
    rw [hb, hb] at h
    have e : k₁.toNat * n + p₁.toNat = k₂.toNat * n + p₂.toNat := by omega
    have hk : k₁.toNat = k₂.toNat := by
      have := congrArg (· / n) e
      simp only [Nat.add_comm (k₁.toNat * n), Nat.add_comm (k₂.toNat * n),
        Nat.add_mul_div_right _ _ (show 0 < n by omega), Nat.div_eq_of_lt hp₁, Nat.div_eq_of_lt hp₂] at this
      omega
    exact ⟨Ratsol.UInt256.ext' (show p₁.toNat = p₂.toNat by rw [hk] at e; omega), Ratsol.UInt256.ext' hk⟩
  have hbound : ∀ (p k : UInt256) (i : Nat), p.toNat < n → k.toNat < 2 ^ 160 → i < w →
      b p k * w + i < 2 ^ 256 := by
    intro p k i hp hk hi
    have h1 : b p k + 1 ≤ (2 ^ 160 + 1) * n := by
      have : k.toNat * n ≤ (2 ^ 160 - 1) * n := Nat.mul_le_mul_right _ (by omega)
      rw [hb]; omega
    have h2 : (b p k + 1) * w ≤ (2 ^ 160 + 1) * 2 ^ 95 := by
      refine Nat.le_trans (Nat.mul_le_mul_right w h1) ?_
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hn
    have h3 : (2 ^ 160 + 1) * 2 ^ 95 < 2 ^ 256 := by decide
    rw [Nat.add_mul] at h2
    omega
  have hval : ∀ (p k : UInt256) (i : Nat), p.toNat < n → k.toNat < 2 ^ 160 → i < w →
      ((UInt256.ofNat (b p k * w)).add (.ofNat i)).toNat = b p k * w + i := by
    intro p k i hp hk hi
    rw [Ratsol.UInt256.add_ofNat, Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (hbound p k i hp hk hi),
      Nat.mod_eq_of_lt (hbound p k i hp hk hi)]
  have inj : MembersInjective (fun p k => .ofNat (b p k * w)) n w := by
    refine ⟨fun p₁ p₂ k₁ k₂ i₁ i₂ hp₁ hp₂ hk₁ hk₂ hi₁ hi₂ h => ?_, fun p k i hp hk hi => ?_⟩
    · have h := congrArg UInt256.toNat h
      rw [hval _ _ _ hp₁ hk₁ hi₁, hval _ _ _ hp₂ hk₂ hi₂] at h
      have hq := congrArg (· / w) h
      simp only [Nat.add_comm (_ * w), Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hi₁,
        Nat.div_eq_of_lt hi₂, Nat.zero_add] at hq
      obtain ⟨hp, hk⟩ := binj _ _ _ _ hp₁ hp₂ hq
      rw [hq] at h
      exact ⟨hp, hk, by omega⟩
    · show n ≤ ((UInt256.ofNat (b p k * w)).add (.ofNat i)).toNat
      rw [hval _ _ _ hp hk hi]
      have : b p k ≤ b p k * w := Nat.le_mul_of_pos_right _ hw
      rw [hb] at this ⊢
      omega
  refine ⟨_, ⟨fun p₁ p₂ k₁ k₂ hp₁ hp₂ hk₁ hk₂ h => ?_, fun p k hp hk => ?_⟩, inj⟩
  · obtain ⟨hp, hk, _⟩ := inj.1 p₁ p₂ k₁ k₂ 0 0 hp₁ hp₂ hk₁ hk₂ hw hw
      (congrArg (UInt256.add · (.ofNat 0)) h)
    exact ⟨hp, hk⟩
  · have := inj.2 p k 0 hp hk hw
    rwa [add_ofNat_zero] at this

end Ratsol.Layout
