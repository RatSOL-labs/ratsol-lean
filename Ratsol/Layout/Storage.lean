import Ratsol.Abi.Types
import Ratsol.Layout.Packed

/-!
# Storage layout: where each state variable goes

Solidity's rule for the subset (the Solidity documentation, "Layout of State Variables in Storage"):
state variables are placed in declaration order, starting at byte 0 of slot 0. Each takes
`storageSize` bytes from the current offset in the current slot, counted from the least significant
byte of the slot's word; if it does not fit in what is left of the slot, it goes to byte 0 of the
next slot. A mapping takes 32 bytes, so it always gets a slot of its own, and the variable after it
starts a new slot. (The value of `m[k]` lives elsewhere, at `mappingSlot p k` for the mapping's slot
`p`: see `Ratsol.Layout.Mapping`.)

`layout` applies this rule to a list of declarations. Its result is what `solc` reports as
`storageLayout`: a slot and an offset for each variable. Comparing the two is a check, not a proof
(two independent implementations that agree), and is done by `Ratsol.Solc.CrossCheck`.

What is proved here is that the rule never puts two variables in the same bytes
(`layout_pairwise_disjoint`), and that a mapping's slot is used by no other variable
(`layout_mapping_alone`). Proofs about one variable rely on both: writing it leaves the others as
they were.
-/

namespace Ratsol.Layout

open Ratsol.Abi

/-- A state variable declaration. -/
structure Decl where
  name : String
  type : SolType
  deriving DecidableEq, Repr

/-- An immutable's declaration. It has no place in storage: its value is a part of the runtime code. -/
structure Immutable where
  name : String
  type : SolType
  /-- The number of its declaration in `solc`'s AST, by which the Yul names it. -/
  id : Nat
  deriving DecidableEq, Repr

/-- A state variable and its place in storage: its slot, and the byte offset within the slot's word
where it starts. -/
structure Placed where
  name : String
  type : SolType
  slot : Nat
  offset : Nat
  deriving DecidableEq, Repr

namespace Placed

/-- Bytes the variable takes. -/
def size (p : Placed) : Nat := p.type.storageSize

/-- The bytes the variable takes, as a `Field` (meaningful for value types). -/
def field (p : Placed) : Field := ⟨p.slot, p.offset, p.size⟩

end Placed

/-- Where a variable of `size` bytes starts, when the previous one ended at byte `offset` of `slot`:
there if it fits, else at byte 0 of the next slot. -/
def nextPlace (slot offset size : Nat) : Nat × Nat :=
  if offset + size ≤ 32 then (slot, offset) else (slot + 1, 0)

/-- The layout of `ds` when the first free byte is `offset` in `slot`. -/
def layoutFrom (slot offset : Nat) : List Decl → List Placed
  | [] => []
  | d :: ds =>
    let p := nextPlace slot offset d.type.storageSize
    ⟨d.name, d.type, p.1, p.2⟩ :: layoutFrom p.1 (p.2 + d.type.storageSize) ds

/-- The storage layout of a contract whose state variables are `ds`, in declaration order. -/
def layout (ds : List Decl) : List Placed := layoutFrom 0 0 ds

/-- The place of the variable named `name`. -/
def findPlaced? (l : List Placed) (name : String) : Option Placed := l.find? (·.name == name)

/-! ## No two variables share a byte -/

/-- A variable's first byte, counting the bytes of all slots in order. -/
def Placed.start (p : Placed) : Nat := 32 * p.slot + p.offset

theorem nextPlace_spec {slot offset size : Nat} (ho : offset ≤ 32) (hs : size ≤ 32) :
    32 * slot + offset ≤ 32 * (nextPlace slot offset size).1 + (nextPlace slot offset size).2 ∧
      (nextPlace slot offset size).2 + size ≤ 32 := by
  unfold nextPlace; split <;> simp <;> omega

/-- Every variable placed from `(slot, offset)` starts at or after it, and fits in its slot. -/
theorem layoutFrom_bound {slot offset : Nat} {ds : List Decl} (ho : offset ≤ 32)
    (hds : ∀ d ∈ ds, d.type.storageSize ≤ 32) :
    ∀ p ∈ layoutFrom slot offset ds, 32 * slot + offset ≤ p.start ∧ p.offset + p.size ≤ 32 := by
  induction ds generalizing slot offset with
  | nil => simp [layoutFrom]
  | cons d ds ih =>
    have hd := hds d (by simp)
    have hn := nextPlace_spec (slot := slot) ho hd
    intro p hp
    simp only [layoutFrom, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hn.1, hn.2⟩
    · have := ih (by omega) (fun d' h => hds d' (by simp [h])) p hp
      exact ⟨by omega, this.2⟩

/-- Each variable ends at or before the start of every later one. -/
theorem layoutFrom_pairwise {slot offset : Nat} {ds : List Decl} (ho : offset ≤ 32)
    (hds : ∀ d ∈ ds, d.type.storageSize ≤ 32) :
    (layoutFrom slot offset ds).Pairwise (fun p q => p.start + p.size ≤ q.start) := by
  induction ds generalizing slot offset with
  | nil => simp [layoutFrom]
  | cons d ds ih =>
    have hd := hds d (by simp)
    have hn := nextPlace_spec (slot := slot) ho hd
    have hds' : ∀ d' ∈ ds, d'.type.storageSize ≤ 32 := fun d' h => hds d' (by simp [h])
    simp only [layoutFrom, List.pairwise_cons]
    refine ⟨fun q hq => ?_, ih (by omega) hds'⟩
    have := (layoutFrom_bound (by omega) hds' q hq).1
    simp only [Placed.start, Placed.size] at this ⊢
    omega

/-- Two different variables are in different slots, or in bytes of the same slot that do not
overlap. -/
theorem layout_pairwise_disjoint {ds : List Decl} (hds : ∀ d ∈ ds, d.type.WellFormed) :
    (layout ds).Pairwise (fun p q => p.slot ≠ q.slot ∨ p.field.Disjoint q.field) := by
  have hle : ∀ d ∈ ds, d.type.storageSize ≤ 32 := fun d h => SolType.storageSize_le (hds d h)
  have hb := layoutFrom_bound (slot := 0) (Nat.zero_le _) hle
  refine (layoutFrom_pairwise (slot := 0) (Nat.zero_le _) hle).imp_of_mem ?_
  intro p q hp hq h
  have := (hb p hp).2; have := (hb q hq).2
  simp only [Placed.start, Placed.field, Field.Disjoint, Placed.size] at *
  by_cases hs : p.slot = q.slot
  · right; left; rw [hs] at h; omega
  · left; exact hs

/-- Every variable fits in its slot. -/
theorem layout_fits {ds : List Decl} (hds : ∀ d ∈ ds, d.type.WellFormed) :
    ∀ p ∈ layout ds, p.offset + p.size ≤ 32 := fun p hp =>
  (layoutFrom_bound (Nat.zero_le _) (fun d h => SolType.storageSize_le (hds d h)) p hp).2

/-- The layout keeps the declarations' names and types, in order. -/
theorem layoutFrom_decls (slot offset : Nat) (ds : List Decl) :
    (layoutFrom slot offset ds).map (fun p => (⟨p.name, p.type⟩ : Decl)) = ds := by
  induction ds generalizing slot offset with
  | nil => rfl
  | cons d ds ih => simp [layoutFrom, ih]

theorem layout_type_mem {ds : List Decl} {p : Placed} (hp : p ∈ layout ds) :
    (⟨p.name, p.type⟩ : Decl) ∈ ds := by
  rw [← layoutFrom_decls 0 0 ds]; exact List.mem_map_of_mem hp

/-- No other variable shares a mapping's slot. -/
theorem layout_mapping_alone {ds : List Decl} (hds : ∀ d ∈ ds, d.type.WellFormed) :
    (layout ds).Pairwise (fun p q => ¬ p.type.IsValue ∨ ¬ q.type.IsValue → p.slot ≠ q.slot) := by
  refine (layout_pairwise_disjoint hds).imp_of_mem ?_
  intro p q hp hq h hm heq
  have hpw := hds _ (layout_type_mem hp); have hqw := hds _ (layout_type_mem hq)
  have hp0 := SolType.storageSize_pos hpw; have hq0 := SolType.storageSize_pos hqw
  have := layout_fits hds p hp; have := layout_fits hds q hq
  have hsize : ∀ t : SolType, ¬ t.IsValue → t.storageSize = 32 := by
    intro t ht; cases t <;> simp_all [SolType.IsValue, SolType.storageSize]
  rcases h with h | h
  · exact h heq
  · simp only [Placed.field, Field.Disjoint, Placed.size] at *
    rcases hm with hm | hm <;> have := hsize _ hm <;> omega

end Ratsol.Layout
