import Ratsol.Abi.Selector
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

The members of a struct are placed by the same rule, in their order, except that a struct starts a new
slot and so does what comes after it. `expand` replaces each struct by its members, and those of the
structs inside it: a variable `limits` of a struct type becomes `limits.maxDebt`, `limits.keeper`, and
so on (a Solidity name has no `.`), and a mark says which of them start a new slot. The value of
`m[k]`, for a mapping `m` to a struct, is laid out like a contract whose variables are the members,
from the slot of `m[k]` on: `structLayout`.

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

/-- A struct's definition: the name `solc` gives it (`Vault.Position`) and its members, in order. -/
structure StructDecl where
  name : String
  members : List Decl
  deriving DecidableEq, Repr

/-- Something to place that is not a struct: a state variable, or a member of a struct by the path to
it. `aligned` says that it starts a new slot. -/
structure Item where
  name : String
  type : SolType
  aligned : Bool
  deriving DecidableEq, Repr

/-- `ds` with each struct replaced by its members, as `structs` has them, by the struct's name. The first
item starts a new slot if `aligned`. A struct that `structs` does not have stays as it is. -/
def expandWith (structs : List (String × List Item)) (aligned : Bool) : List Decl → List Item
  | [] => []
  | d :: ds =>
    let members := match d.type with
      | .struct s => structs.lookup s
      | _ => none
    match members with
    | none => ⟨d.name, d.type, aligned⟩ :: expandWith structs false ds
    | some ms =>
      (ms.zipIdx.map fun (m, i) => ⟨d.name ++ "." ++ m.name, m.type, i == 0 || m.aligned⟩) ++
        expandWith structs true ds

/-- The members of each struct of `structs`, without structs. A struct must come after the ones its
members have the types of. -/
def structItems (structs : List StructDecl) : List (String × List Item) :=
  structs.foldl (fun done s => done ++ [(s.name, expandWith done false s.members)]) []

/-- `ds` with each struct replaced by its members. -/
def expand (structs : List StructDecl) (ds : List Decl) : List Item :=
  expandWith (structItems structs) false ds

/-- The types `ts` with each struct replaced by the types of its members: the ABI encodes a struct whose
members have value types as these, one after the other. -/
def expandTypes (structs : List StructDecl) (ts : List SolType) : List SolType :=
  (expand structs (ts.map (⟨"", ·⟩))).map (·.type)

/-- The ABI name of each struct of `structs`: the tuple of its members' types. A struct must come after
the ones its members have the types of. -/
def structTuples (structs : List StructDecl) : List (String × String) :=
  structs.foldl (fun done s => done ++ [(s.name, tupleName done (s.members.map (·.type)))]) []

/-- An immutable's declaration. It has no place in storage: its value is a part of the runtime code. -/
structure Immutable where
  name : String
  type : SolType
  /-- The number of its declaration in `solc`'s AST, by which the Yul names it. -/
  id : Nat
  deriving DecidableEq, Repr

/-- A state variable, or a member of one, and its place in storage: its slot, and the byte offset within the slot's word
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
there if it fits and need not start a new slot (`aligned`), else at byte 0 of the next slot. -/
def nextPlace (slot offset size : Nat) (aligned : Bool := false) : Nat × Nat :=
  if offset + size ≤ 32 ∧ (aligned = false ∨ offset = 0) then (slot, offset) else (slot + 1, 0)

/-- The layout of `ds` when the first free byte is `offset` in `slot`. -/
def layoutFrom (slot offset : Nat) : List Item → List Placed
  | [] => []
  | d :: ds =>
    let p := nextPlace slot offset d.type.storageSize d.aligned
    ⟨d.name, d.type, p.1, p.2⟩ :: layoutFrom p.1 (p.2 + d.type.storageSize) ds

/-- The storage layout of a contract whose state variables are `ds`, in declaration order. -/
def layout (ds : List Decl) (structs : List StructDecl := []) : List Placed :=
  layoutFrom 0 0 (expand structs ds)

/-- The layout of the members of the struct `name`, from the slot where the struct starts, if `structs`
has it. -/
def structLayout (structs : List StructDecl) (name : String) : Option (List Placed) :=
  ((structItems structs).lookup name).map (layoutFrom 0 0)

/-- The number of slots that a list of variables takes. -/
def slotCount (l : List Placed) : Nat := (l.map (·.slot)).foldl max 0 + 1

/-- The place of the variable named `name`. -/
def findPlaced? (l : List Placed) (name : String) : Option Placed := l.find? (·.name == name)

/-! ## No two variables share a byte -/

/-- A variable's first byte, counting the bytes of all slots in order. -/
def Placed.start (p : Placed) : Nat := 32 * p.slot + p.offset

theorem nextPlace_spec {slot offset size : Nat} {aligned : Bool} (ho : offset ≤ 32) (hs : size ≤ 32) :
    32 * slot + offset ≤ 32 * (nextPlace slot offset size aligned).1 +
        (nextPlace slot offset size aligned).2 ∧
      (nextPlace slot offset size aligned).2 + size ≤ 32 := by
  unfold nextPlace; split <;> simp <;> omega

/-- Every variable placed from `(slot, offset)` starts at or after it, and fits in its slot. -/
theorem layoutFrom_bound {slot offset : Nat} {ds : List Item} (ho : offset ≤ 32)
    (hds : ∀ d ∈ ds, d.type.storageSize ≤ 32) :
    ∀ p ∈ layoutFrom slot offset ds, 32 * slot + offset ≤ p.start ∧ p.offset + p.size ≤ 32 := by
  induction ds generalizing slot offset with
  | nil => simp [layoutFrom]
  | cons d ds ih =>
    have hd := hds d (by simp)
    have hn := nextPlace_spec (slot := slot) (aligned := d.aligned) ho hd
    intro p hp
    simp only [layoutFrom, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hn.1, hn.2⟩
    · have := ih (by omega) (fun d' h => hds d' (by simp [h])) p hp
      exact ⟨by omega, this.2⟩

/-- Each variable ends at or before the start of every later one. -/
theorem layoutFrom_pairwise {slot offset : Nat} {ds : List Item} (ho : offset ≤ 32)
    (hds : ∀ d ∈ ds, d.type.storageSize ≤ 32) :
    (layoutFrom slot offset ds).Pairwise (fun p q => p.start + p.size ≤ q.start) := by
  induction ds generalizing slot offset with
  | nil => simp [layoutFrom]
  | cons d ds ih =>
    have hd := hds d (by simp)
    have hn := nextPlace_spec (slot := slot) (aligned := d.aligned) ho hd
    have hds' : ∀ d' ∈ ds, d'.type.storageSize ≤ 32 := fun d' h => hds d' (by simp [h])
    simp only [layoutFrom, List.pairwise_cons]
    refine ⟨fun q hq => ?_, ih (by omega) hds'⟩
    have := (layoutFrom_bound (by omega) hds' q hq).1
    simp only [Placed.start, Placed.size] at this ⊢
    omega

/-- Two different variables are in different slots, or in bytes of the same slot that do not
overlap. -/
theorem layout_pairwise_disjoint {ds : List Item} (hds : ∀ d ∈ ds, d.type.WellFormed) :
    (layoutFrom 0 0 ds).Pairwise (fun p q => p.slot ≠ q.slot ∨ p.field.Disjoint q.field) := by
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
theorem layout_fits {ds : List Item} (hds : ∀ d ∈ ds, d.type.WellFormed) :
    ∀ p ∈ layoutFrom 0 0 ds, p.offset + p.size ≤ 32 := fun p hp =>
  (layoutFrom_bound (Nat.zero_le _) (fun d h => SolType.storageSize_le (hds d h)) p hp).2

/-- The layout keeps the declarations' names and types, in order. -/
theorem layoutFrom_decls (slot offset : Nat) (ds : List Item) :
    (layoutFrom slot offset ds).map (fun p => (⟨p.name, p.type⟩ : Decl)) =
      ds.map fun d => ⟨d.name, d.type⟩ := by
  induction ds generalizing slot offset with
  | nil => rfl
  | cons d ds ih => simp [layoutFrom, ih]

theorem layout_type_mem {ds : List Item} {p : Placed} (hp : p ∈ layoutFrom 0 0 ds) :
    ∃ d ∈ ds, d.type = p.type := by
  have h : (⟨p.name, p.type⟩ : Decl) ∈ ds.map fun d => ⟨d.name, d.type⟩ := by
    rw [← layoutFrom_decls 0 0 ds]; exact List.mem_map_of_mem hp
  obtain ⟨d, hd, he⟩ := List.mem_map.1 h
  exact ⟨d, hd, congrArg Decl.type he⟩

/-- No other variable shares a mapping's slot. -/
theorem layout_mapping_alone {ds : List Item} (hds : ∀ d ∈ ds, d.type.WellFormed) :
    (layoutFrom 0 0 ds).Pairwise (fun p q => ¬ p.type.IsValue ∨ ¬ q.type.IsValue → p.slot ≠ q.slot) := by
  refine (layout_pairwise_disjoint hds).imp_of_mem ?_
  intro p q hp hq h hm heq
  obtain ⟨d, hd, hdp⟩ := layout_type_mem hp
  obtain ⟨e, he, heq'⟩ := layout_type_mem hq
  have hpw := hdp ▸ hds d hd; have hqw := heq' ▸ hds e he
  have hp0 := SolType.storageSize_pos hpw; have hq0 := SolType.storageSize_pos hqw
  have := layout_fits hds p hp; have := layout_fits hds q hq
  have hsize : ∀ t : SolType, ¬ t.IsValue → t.storageSize = 32 := by
    intro t ht; cases t <;> simp_all [SolType.IsValue, SolType.storageSize]
  rcases h with h | h
  · exact h heq
  · simp only [Placed.field, Field.Disjoint, Placed.size] at *
    rcases hm with hm | hm <;> have := hsize _ hm <;> omega

end Ratsol.Layout
