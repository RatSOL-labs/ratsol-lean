import Ratsol.Layout.Mapping

/-!
# Storage layout: mappings inside mappings

The value of `m[a][b]`, for a mapping of mappings `m` declared at slot `p`, is the entry for `b` of
the mapping at the slot of `m[a]`: `mappingSlot (mappingSlot p a) b`. The slot of the inner mapping is
a hash, not a static slot, so `MappingSlotsInjective n` says nothing about `m[a][b]`.

The same property for every pair of addresses would be false for every function: there are `2 ^ 320`
pairs and `2 ^ 256` slots. So what a theorem assumes is about the entries it names, one at a time:

- `NestedSlotApart n p a b`: the slot of `m[a][b]` is no static slot, and not the slot of an entry
  `m'[k]` of a mapping at a static slot, for any address `k`;
- `NestedSlotsDistinct p a b q c d`: the slots of `m[a][b]` and `m'[c][d]` are different unless the
  mappings and the keys are the same.

`nestedSlots_satisfiable` proves that some function has these properties for any list of entries,
together with `SlotsInjective`, so the hypotheses do not contradict each other by their form.
-/

namespace Ratsol.Layout

open EvmYul

/-- `NestedSlotApart` for a slot function `f`. -/
def NestedApart (f : UInt256 → UInt256 → UInt256) (n p a b : Nat) : Prop :=
  n ≤ (f (f (.ofNat p) (.ofNat a)) (.ofNat b)).toNat ∧
  ∀ q k : UInt256, q.toNat < n → k.toNat < 2 ^ 160 → f (f (.ofNat p) (.ofNat a)) (.ofNat b) ≠ f q k

/-- `NestedSlotsDistinct` for a slot function `f`. -/
def NestedDistinct (f : UInt256 → UInt256 → UInt256) (p a b q c d : Nat) : Prop :=
  f (f (.ofNat p) (.ofNat a)) (.ofNat b) = f (f (.ofNat q) (.ofNat c)) (.ofNat d) →
    p = q ∧ a = c ∧ b = d

/-- The slot of `m[a][b]`, for `m` at slot `p`, is none of the `n` static slots and not the slot of an
address-keyed entry of a mapping at one of them. -/
abbrev NestedSlotApart (n p a b : Nat) : Prop := NestedApart mappingSlot n p a b

/-- The slots of `m[a][b]` and `m'[c][d]`, for `m` at slot `p` and `m'` at slot `q`, are equal only for
the same mapping and the same keys. -/
abbrev NestedSlotsDistinct (p a b q c d : Nat) : Prop := NestedDistinct mappingSlot p a b q c d

/-- The hypotheses are not contradictory: for any list of entries `(p, a, b)` of mappings at static
slots with address keys, some function is collision-free on them and in the sense of
`SlotsInjective`. -/
theorem nestedSlots_satisfiable (n : Nat) (hn : n ≤ 2 ^ 94) (es : List (Nat × Nat × Nat))
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2.1 < 2 ^ 160 ∧ e.2.2 < 2 ^ 160) (hlen : es.length ≤ 2 ^ 254) :
    ∃ f, SlotsInjective f n ∧ (∀ e ∈ es, NestedApart f n e.1 e.2.1 e.2.2) ∧
      ∀ e ∈ es, ∀ e' ∈ es, NestedDistinct f e.1 e.2.1 e.2.2 e'.1 e'.2.1 e'.2.2 := by
  obtain ⟨g, hg⟩ : ∃ g : UInt256 → UInt256 → UInt256, ∀ p k, g p k = .ofNat (n + k.toNat * n + p.toNat) :=
    ⟨_, fun _ _ => rfl⟩
  have hbound : ∀ p k : UInt256, p.toNat < n → k.toNat < 2 ^ 160 →
      n + k.toNat * n + p.toNat < 2 ^ 255 := by
    intro p k hp hk
    have h1 : k.toNat * n ≤ (2 ^ 160 - 1) * n := Nat.mul_le_mul_right _ (by omega)
    have h2 : (2 ^ 160 - 1) * n + 2 * n ≤ (2 ^ 160 + 1) * 2 ^ 94 := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul (by omega) hn
    have h3 : (2 ^ 160 + 1) * 2 ^ 94 < 2 ^ 255 := by decide
    omega
  have hgv : ∀ p k : UInt256, p.toNat < n → k.toNat < 2 ^ 160 →
      (g p k).toNat = n + k.toNat * n + p.toNat := by
    intro p k hp hk
    have := hbound p k hp hk
    rw [hg, Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ginj : ∀ p₁ p₂ k₁ k₂ : UInt256, p₁.toNat < n → p₂.toNat < n → k₁.toNat < 2 ^ 160 →
      k₂.toNat < 2 ^ 160 → g p₁ k₁ = g p₂ k₂ → p₁ = p₂ ∧ k₁ = k₂ := by
    intro p₁ p₂ k₁ k₂ hp₁ hp₂ hk₁ hk₂ h
    have e := congrArg UInt256.toNat h
    rw [hgv _ _ hp₁ hk₁, hgv _ _ hp₂ hk₂] at e
    have hpos : 0 < n := by omega
    have e : k₁.toNat * n + p₁.toNat = k₂.toNat * n + p₂.toNat := by omega
    have hk : k₁.toNat = k₂.toNat := by
      have := congrArg (· / n) e
      simp only [Nat.add_comm (k₁.toNat * n), Nat.add_comm (k₂.toNat * n),
        Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hp₁, Nat.div_eq_of_lt hp₂] at this
      omega
    have hp : p₁.toNat = p₂.toNat := by rw [hk] at e; omega
    exact ⟨Ratsol.UInt256.ext' hp, Ratsol.UInt256.ext' hk⟩
  have small : ∀ x, x < 2 ^ 160 → (UInt256.ofNat x).toNat = x := fun x hx => by
    rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- the entries listed get the slots from `2 ^ 255` on, in the order of the list
  let pairs := es.map fun e => ((g (.ofNat e.1) (.ofNat e.2.1)).toNat, (UInt256.ofNat e.2.2).toNat)
  classical
  let f : UInt256 → UInt256 → UInt256 := fun p k =>
    if p.toNat < n then g p k else .ofNat (2 ^ 255 + pairs.idxOf (p.toNat, k.toNat))
  have hfg : ∀ p k : UInt256, p.toNat < n → f p k = g p k := fun p k hp => by simp only [f, hp, ite_true]
  have hentry : ∀ e ∈ es, (UInt256.ofNat e.1).toNat < n ∧ (UInt256.ofNat e.2.1).toNat < 2 ^ 160 := by
    intro e he
    obtain ⟨hp, ha, _⟩ := hes e he
    rw [small _ (by omega), small _ ha]
    exact ⟨hp, ha⟩
  have hmem : ∀ e ∈ es, ((g (.ofNat e.1) (.ofNat e.2.1)).toNat, (UInt256.ofNat e.2.2).toNat) ∈ pairs := fun e he =>
    List.mem_map_of_mem he
  have hidx : ∀ e ∈ es, pairs.idxOf ((g (.ofNat e.1) (.ofNat e.2.1)).toNat, (UInt256.ofNat e.2.2).toNat) < 2 ^ 254 := by
    intro e he
    have := List.idxOf_lt_length_iff.2 (hmem e he)
    simp only [pairs, List.length_map] at this ⊢
    omega
  have hnested : ∀ e ∈ es, f (f (.ofNat e.1) (.ofNat e.2.1)) (.ofNat e.2.2)
      = .ofNat (2 ^ 255 + pairs.idxOf ((g (.ofNat e.1) (.ofNat e.2.1)).toNat, (UInt256.ofNat e.2.2).toNat)) := by
    intro e he
    obtain ⟨hp, ha⟩ := hentry e he
    have hge : ¬(g (.ofNat e.1) (.ofNat e.2.1)).toNat < n := by rw [hgv _ _ hp ha]; omega
    rw [hfg _ _ hp]
    simp only [f, hge, ite_false]
  have hvalue : ∀ e ∈ es, (f (f (.ofNat e.1) (.ofNat e.2.1)) (.ofNat e.2.2)).toNat
      = 2 ^ 255 + pairs.idxOf ((g (.ofNat e.1) (.ofNat e.2.1)).toNat, (UInt256.ofNat e.2.2).toNat) := by
    intro e he
    have := hidx e he
    rw [hnested e he, Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨f, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p₁ p₂ k₁ k₂ hp₁ hp₂ hk₁ hk₂ h
    rw [hfg _ _ hp₁, hfg _ _ hp₂] at h
    exact ginj _ _ _ _ hp₁ hp₂ hk₁ hk₂ h
  · intro p k hp hk
    rw [hfg _ _ hp, hgv _ _ hp hk]
    omega
  · intro e he
    refine ⟨by rw [hvalue e he]; omega, fun q k hq hk h => ?_⟩
    have h := congrArg UInt256.toNat h
    rw [hvalue e he, hfg _ _ hq, hgv _ _ hq hk] at h
    have := hbound q k hq hk
    omega
  · intro e he e' he' h
    have h := congrArg UInt256.toNat h
    rw [hvalue e he, hvalue e' he'] at h
    have h := (List.idxOf_inj (hmem e he)).1 (Nat.add_left_cancel h)
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain ⟨hp, ha⟩ := hentry e he
    obtain ⟨hp', ha'⟩ := hentry e' he'
    obtain ⟨h₃, h₄⟩ := ginj _ _ _ _ hp hp' ha ha' (Ratsol.UInt256.ext' h₁)
    obtain ⟨b1, b2, b3⟩ := hes e he
    obtain ⟨b1', b2', b3'⟩ := hes e' he'
    refine ⟨?_, ?_, ?_⟩
    · simpa only [small _ (show e.1 < 2 ^ 160 by omega), small _ (show e'.1 < 2 ^ 160 by omega)]
        using congrArg UInt256.toNat h₃
    · simpa only [small _ b2, small _ b2'] using congrArg UInt256.toNat h₄
    · simpa only [small _ b3, small _ b3'] using h₂

end Ratsol.Layout
