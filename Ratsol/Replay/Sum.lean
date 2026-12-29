import Ratsol.Spec.Term
import Ratsol.Layout.MemberSlot
import Ratsol.Yul.Storage
import Mathlib.Data.List.Dedup

/-!
# The sum over a mapping on a concrete storage

`sum(m)` is the sum of `m[a]` over all `2 ^ 160` addresses (`Ratsol.Ghost.mappingSum`), so it cannot
be computed by trying every address. On a concrete storage it can be computed from the slots the
storage holds, if each is one the replay can name: a static slot below `n`, the entry of a mapping at
a slot below `n` for an address it knows, a slot after it that belongs to the same struct, or the entry
`m'[a][b]` of a mapping of mappings there for two addresses it knows (`knownSlot`). Under the collision
freedom of keccak256 that the theorems assume, `MappingSlotsInjective n`, `NestedSlotsApart n` for the
entries `m'[a][b]` and `MemberSlotsApart n span` for the slots of structs (`EntriesApart`), no other
address has an entry in such a storage: an entry of `m` for another address would be a slot of the
storage, so one of these, and none can be. So the sum is the sum of `m[a]` over the known
addresses, each once (`sumOver?`, proved right by `sumOver?_sound`). If the storage holds a slot that
is not known, the sum is not computed.
-/

namespace Ratsol.Replay

open EvmYul Ratsol.Layout Ratsol.Spec Ratsol.Ghost

theorem sumBelow_zero : ∀ n, sumBelow (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by simp only [sumBelow, sumBelow_zero n]

/-- `f 0 + … + f (n - 1)` is the sum of `f` over the elements of `L`, if `L` has no element twice,
    each below `n`, and `f` is 0 below `n` outside `L`. -/
theorem sumBelow_eq_sum (n : Nat) :
    ∀ (L : List Nat) (f : Nat → Nat), L.Nodup → (∀ a ∈ L, a < n) →
      (∀ a, a < n → a ∉ L → f a = 0) → sumBelow f n = (L.map f).sum
  | [], f, _, _, h => by
    rw [sumBelow_congr (g := fun _ => 0) fun a ha => h a ha (List.not_mem_nil)]
    simp only [List.map_nil, List.sum_nil]
    exact sumBelow_zero n
  | a :: L, f, hnd, hlt, h => by
    obtain ⟨haL, hnd⟩ := List.nodup_cons.1 hnd
    let g : Nat → Nat := fun x => if x = a then 0 else f x
    have ih := sumBelow_eq_sum n L g hnd (fun x hx => hlt x (List.mem_cons_of_mem a hx))
      fun x hx hxL => by
        by_cases hxa : x = a
        · simp [g, hxa]
        · simp only [g, hxa, ite_false]
          exact h x hx (by simp [hxa, hxL])
    have hu := sumBelow_update (f := f) (g := g) (hlt a (List.mem_cons_self ..))
      fun x _ hxa => by simp [g, hxa]
    have hmap : L.map g = L.map f :=
      List.map_congr_left fun x hx => by
        simp [g, show x ≠ a from fun e => haL (e ▸ hx)]
    simp only [g, ite_true] at hu
    rw [List.map_cons, List.sum_cons]
    rw [ih, hmap] at hu
    omega

/-- What the replay assumes of keccak256 for the entries `m[a][b]` of the mappings of mappings at the
    `n` static slots, for the keys `xs` that are addresses: `NestedSlotApart` for each. -/
def NestedSlotsApart (n : Nat) (xs : List Nat) : Prop :=
  ∀ p < n, ∀ a ∈ xs, ∀ b ∈ xs, a < 2 ^ 160 → b < 2 ^ 160 → NestedSlotApart n p a b

/-- What the replay assumes of keccak256 for the slots after the first of the structs in the mappings at
    the `n` static slots, for the keys `xs` that are addresses: none of the first `span` is the slot of
    an entry. `MemberSlotsInjective n span` says so (`memberSlotsApart`). -/
def MemberSlotsApart (n span : Nat) (xs : List Nat) : Prop :=
  ∀ p < n, ∀ a ∈ xs, a < 2 ^ 160 → ∀ i < span, i ≠ 0 → ∀ q k : UInt256, q.toNat < n → k.toNat < 2 ^ 160 →
    memberSlot (.ofNat p) (.ofNat a) i ≠ mappingSlot q k

theorem memberSlotsApart {n span : Nat} (h : MemberSlotsInjective n span) (xs : List Nat) :
    MemberSlotsApart n span xs := by
  intro p hp a _ ha i hi hi' q k hq hk he
  rw [← memberSlot_zero] at he
  exact hi' (h.1 _ _ _ _ i 0 (by rw [Ratsol.UInt256.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hp)
    hq (by rw [Ratsol.UInt256.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha) hk hi (by omega)
    he).2.2

/-- What the replay assumes of the entries of mappings besides `MappingSlotsInjective n`. -/
structure EntriesApart (n span : Nat) (xs : List Nat) : Prop where
  nested : NestedSlotsApart n xs
  members : MemberSlotsApart n span xs

/-- A slot the replay can name: a static slot below `n`, or the entry of a mapping at a slot below
    `n` for one of the addresses `as`, one of the `span` slots from there on, or the entry for two of
    them if it is a mapping of mappings. -/
def knownSlot (n span : Nat) (as : List Nat) (k : UInt256) : Bool :=
  decide (k.toNat < n) ||
    (as.any fun a => (List.range n).any fun q => decide (k = mappingSlot (.ofNat q) (.ofNat a))) ||
    (as.any fun a => as.any fun b => (List.range n).any fun q =>
      decide (k = mappingSlot (mappingSlot (.ofNat q) (.ofNat a)) (.ofNat b))) ||
    as.any fun a => (List.range n).any fun q => (List.range span).any fun i =>
      i != 0 && decide (k = memberSlot (.ofNat q) (.ofNat a) i)

/-- The addresses among `xs`, each once. -/
def addresses (xs : List Nat) : List Nat := (xs.filter (· < 2 ^ 160)).dedup

/-- The sum of the mapping at slot `p` over `σ`, if every slot `σ` holds a non-zero word in is known
    (`knownSlot`) for the addresses among `xs`: the sum of its entries for those addresses. -/
def sumOver? (n span : Nat) (xs : List Nat) (σ : Storage) (p : Nat) : Option Nat :=
  if p < n ∧ σ.toList.all (fun kv => kv.2.toNat == 0 || knownSlot n span (addresses xs) kv.1) then
    some ((addresses xs).map (entry (slotWord σ) p)).sum
  else none

/-- Under collision freedom, a storage that holds non-zero words only in known slots has no entry of
    a mapping below `n` for an address that is not known. -/
theorem entry_eq_zero {n span : Nat} {as : List Nat} {σ : Storage} {p a : Nat}
    (hinj : MappingSlotsInjective n) (hnested : EntriesApart n span as)
    (has : ∀ b ∈ as, b < 2 ^ 160) (hp : p < n)
    (ha : a < 2 ^ 160) (hna : a ∉ as)
    (hall : σ.toList.all (fun kv => kv.2.toNat == 0 || knownSlot n span as kv.1) = true) :
    entry (slotWord σ) p a = 0 := by
  have small : ∀ x, x < 2 ^ 160 → (UInt256.ofNat x).toNat = x := fun x hx => by
    rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpw : (UInt256.ofNat p).toNat < n := by
    rw [Ratsol.UInt256.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hp
  have haw : (UInt256.ofNat a).toNat < 2 ^ 160 := by rw [small a ha]; exact ha
  simp only [entry, slotWord]
  rcases hf : σ.find? (mappingSlot (.ofNat p) (.ofNat a)) with _ | v
  · rfl
  obtain ⟨y, hy, hcmp⟩ := RBTree.RBMap.find?_some_mem_toList hf
  have hky : mappingSlot (.ofNat p) (.ofNat a) = y := by
    rw [Ratsol.Yul.UInt256.compare_eq, Nat.compare_eq_eq] at hcmp
    rcases hk : mappingSlot (.ofNat p) (.ofNat a) with ⟨k⟩
    rcases y with ⟨y⟩
    rw [hk] at hcmp
    exact congrArg UInt256.mk (Fin.ext hcmp)
  have hyv := List.all_eq_true.1 hall (y, v) hy
  simp only [Bool.or_eq_true, beq_iff_eq] at hyv
  rcases hyv with hv | hknown
  · exact hv
  exfalso
  simp only [knownSlot, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, bne_iff_ne] at hknown
  rcases hknown with ((hstatic | ⟨b, hb, q, hq, hyq⟩) | ⟨b, hb, c, hc, q, hq, hyq⟩) | ⟨b, hb, q, hq, i, hi, hi', hyq⟩
  · have := hinj.2 _ _ hpw haw
    rw [hky] at this
    omega
  · have hqw : (UInt256.ofNat q).toNat < n := by
      rw [Ratsol.UInt256.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hq
    have hbw : (UInt256.ofNat b).toNat < 2 ^ 160 := by rw [small b (has b hb)]; exact has b hb
    have hab := (hinj.1 _ _ _ _ hpw hqw haw hbw (hky.trans hyq)).2
    have := congrArg UInt256.toNat hab
    rw [small a ha, small b (has b hb)] at this
    exact hna (this ▸ hb)
  · exact (hnested.nested q hq b hb c hc (has b hb) (has c hc)).2 _ _ hpw haw (hyq.symm.trans hky.symm)
  · exact hnested.members q hq b hb (has b hb) i hi hi' _ _ hpw haw (hyq.symm.trans hky.symm)

theorem mem_addresses {xs : List Nat} {a : Nat} : a ∈ addresses xs ↔ a ∈ xs ∧ a < 2 ^ 160 := by
  simp [addresses, List.mem_dedup, List.mem_filter]

/-- A sum `sumOver?` computes is the sum over the mapping, under collision freedom. -/
theorem sumOver?_sound {n span : Nat} {xs : List Nat} {σ : Storage} {p s : Nat}
    (hinj : MappingSlotsInjective n) (hnested : EntriesApart n span xs)
    (h : sumOver? n span xs σ p = some s) :
    mappingSum (slotWord σ) p = s := by
  unfold sumOver? at h
  split at h
  · rename_i hc
    cases h
    exact sumBelow_eq_sum _ _ _ (List.nodup_dedup _) (fun a ha => (mem_addresses.1 ha).2)
      fun a ha hna => entry_eq_zero hinj
        ⟨fun q hq a ha b hb => hnested.nested q hq a (mem_addresses.1 ha).1 b (mem_addresses.1 hb).1,
          fun q hq a ha => hnested.members q hq a (mem_addresses.1 ha).1⟩
        (fun b hb => (mem_addresses.1 hb).2) hc.1 ha hna hc.2
  · cases h

end Ratsol.Replay
