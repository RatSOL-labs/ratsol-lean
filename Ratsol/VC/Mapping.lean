import Ratsol.Layout.MemberSlot
import Ratsol.Layout.NestedMapping
import Ratsol.VC.Omega

/-!
# Mapping slots under collision freedom

A contract with a mapping reads and writes slots `mappingSlot p k`. After a write, a read of another
slot `s` gives `if s = mappingSlot p k then … else …` (`slotWord_updateStorage`), and the condition
compares two such slots, or such a slot with the slot of an ordinary state variable. Under the
collision freedom hypothesis `hinj : MappingSlotsInjective n`, these conditions are conditions on the
keys:

* `slot_eq_slot hinj`: `mappingSlot p x = mappingSlot q y` is `p = q ∧ x = y`;
* `slot_eq_static hinj`, `static_eq_slot hinj`: `mappingSlot p x = j` and `j = mappingSlot p x` are
  `False` for a static slot `j < n`;

for mappings at slots `p, q < n` and address keys `x, y < 2 ^ 160` (the side conditions). The
proofs of `vc_loop` rewrite with them whenever the context has such an `hinj` (`mappingArgs`), so the
branch conditions on slots become conditions on addresses that `vc_omega` can decide.

For the slot of an entry `m[a][b]` of a mapping inside a mapping, about which a statement assumes
something only when the specification names the entry (`NestedSlotApart`, `NestedSlotsDistinct`):

* `nested_eq_slot`, `nested_eq_static` and the same the other way round: it is not the slot of an entry
  of a mapping at a static slot, nor a static slot;
* `nested_eq_nested`, and the same with the hypothesis the other way round: two such slots are equal
  exactly when the mappings and the keys are.

For the slot `memberSlot p k i` of a member of the struct `m[k]`, under `MemberSlotsInjective n w`:

* `member_eq_member`: two such slots are equal exactly when the mappings, the keys and the positions
  are;
* `member_eq_slot`, `member_eq_static` and the same the other way round: the slot of an entry `m[k]` is
  the one at position 0, and none is a static slot.

`vc_mapping_simp` rewrites with them everywhere in the goal and the hypotheses, using the hypotheses
of implications in the goal for the side conditions (`∀ a < 2 ^ 160, …`, as in a statement about every
other address), and for what the goal assumes of an entry `m[a][b]` inside a `forall`. The slots of two different mappings give `2 = 1 ∧ x = y`, which it reduces to `False`:
`vc_omega` finds no contradiction in such a condition.
-/

namespace Ratsol.VC

open Lean Meta Elab Tactic EvmYul Ratsol.Layout

/-- `n` is below `2 ^ 256` under collision freedom for `n > 0` static slots: the slots of the
    mapping at slot 0 are words of at least `n`. -/
theorem slots_lt_size {n : Nat} (hinj : MappingSlotsInjective n) (hn : 0 < n) :
    n < 2 ^ 256 := by
  have h := hinj.2 (.ofNat 0) (.ofNat 0) (by rw [Ratsol.UInt256.toNat_ofNat]; omega)
    (by rw [Ratsol.UInt256.toNat_ofNat]; decide)
  have := Ratsol.UInt256.toNat_lt (mappingSlot (.ofNat 0) (.ofNat 0))
  omega

/-- Two mapping slots are equal exactly when the mappings and the keys are, for mappings at static
    slots and address keys. -/
theorem slot_eq_slot {n p q x y : Nat} (hinj : MappingSlotsInjective n) (hp : p < n) (hq : q < n)
    (hx : x < 2 ^ 160) (hy : y < 2 ^ 160) :
    (mappingSlot (.ofNat p) (.ofNat x) = mappingSlot (.ofNat q) (.ofNat y)) = (p = q ∧ x = y) := by
  have hn := slots_lt_size hinj (by omega)
  have key : ∀ k, k < 2 ^ 160 → (UInt256.ofNat k).toNat < 2 ^ 160 := fun k hk => by
    rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk
  have slot : ∀ s, s < n → (UInt256.ofNat s).toNat < n := fun s hs => by
    rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hs
  apply propext
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := hinj.1 _ _ _ _ (slot p hp) (slot q hq) (key x hx) (key y hy) h
    rw [Ratsol.UInt256.ofNat_eq_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A mapping slot is not a static slot, for a mapping at a static slot and an address key. -/
theorem slot_eq_static {n p j x : Nat} (hinj : MappingSlotsInjective n) (hp : p < n) (hj : j < n)
    (hx : x < 2 ^ 160) : (mappingSlot (.ofNat p) (.ofNat x) = .ofNat j) = False := by
  have hn := slots_lt_size hinj (by omega)
  apply propext
  refine ⟨fun h => ?_, False.elim⟩
  have := hinj.2 (.ofNat p) (.ofNat x)
    (by rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hp)
    (by rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hx)
  rw [h, Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- A static slot is not a mapping slot, for a mapping at a static slot and an address key. -/
theorem static_eq_slot {n p j x : Nat} (hinj : MappingSlotsInjective n) (hp : p < n) (hj : j < n)
    (hx : x < 2 ^ 160) : (UInt256.ofNat j = mappingSlot (.ofNat p) (.ofNat x)) = False := by
  rw [eq_comm (a := UInt256.ofNat j)]; exact slot_eq_static hinj hp hj hx

section Nested

variable {n p a b q c d x j : Nat}

/-- The slot of a named entry `m[a][b]` is not the slot of an entry of a mapping at a static slot. -/
theorem nested_eq_slot (hinj : MappingSlotsInjective n) (h : NestedSlotApart n p a b) (hq : q < n)
    (hx : x < 2 ^ 160) :
    (mappingSlot (mappingSlot (.ofNat p) (.ofNat a)) (.ofNat b) = mappingSlot (.ofNat q) (.ofNat x))
      = False := by
  have hn := slots_lt_size hinj (by omega)
  exact eq_false (h.2 _ _ (by rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hq)
    (by rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hx))

theorem slot_eq_nested (hinj : MappingSlotsInjective n) (h : NestedSlotApart n p a b) (hq : q < n)
    (hx : x < 2 ^ 160) :
    (mappingSlot (.ofNat q) (.ofNat x) = mappingSlot (mappingSlot (.ofNat p) (.ofNat a)) (.ofNat b))
      = False := by
  rw [eq_comm (a := mappingSlot (.ofNat q) _)]; exact nested_eq_slot hinj h hq hx

/-- The slot of a named entry `m[a][b]` is not a static slot. -/
theorem nested_eq_static (hinj : MappingSlotsInjective n) (h : NestedSlotApart n p a b) (hj : j < n) :
    (mappingSlot (mappingSlot (.ofNat p) (.ofNat a)) (.ofNat b) = .ofNat j) = False := by
  have hn := slots_lt_size hinj (by omega)
  refine eq_false fun he => ?_
  have := h.1
  rw [he, Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem static_eq_nested (hinj : MappingSlotsInjective n) (h : NestedSlotApart n p a b) (hj : j < n) :
    (UInt256.ofNat j = mappingSlot (mappingSlot (.ofNat p) (.ofNat a)) (.ofNat b)) = False := by
  rw [eq_comm (a := UInt256.ofNat j)]; exact nested_eq_static hinj h hj

/-- The slots of two named entries are equal exactly when the mappings and the keys are. -/
theorem nested_eq_nested (h : NestedSlotsDistinct p a b q c d) :
    (mappingSlot (mappingSlot (.ofNat p) (.ofNat a)) (.ofNat b)
        = mappingSlot (mappingSlot (.ofNat q) (.ofNat c)) (.ofNat d)) = (p = q ∧ a = c ∧ b = d) :=
  propext ⟨h, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩

theorem nested_eq_nested' (h : NestedSlotsDistinct q c d p a b) :
    (mappingSlot (mappingSlot (.ofNat p) (.ofNat a)) (.ofNat b)
        = mappingSlot (mappingSlot (.ofNat q) (.ofNat c)) (.ofNat d)) = (p = q ∧ a = c ∧ b = d) := by
  rw [eq_comm (a := mappingSlot (mappingSlot (.ofNat p) _) _), nested_eq_nested h, eq_comm (a := q),
    eq_comm (a := c), eq_comm (a := d)]

end Nested

section Member

variable {n w p q x y j i i' : Nat}

/-- The slots of two members are equal exactly when the mappings, the keys and the positions are. -/
theorem member_eq_member (hinj : MappingSlotsInjective n) (h : MemberSlotsInjective n w) (hp : p < n)
    (hq : q < n) (hx : x < 2 ^ 160) (hy : y < 2 ^ 160) (hi : i < w) (hi' : i' < w) :
    (memberSlot (.ofNat p) (.ofNat x) i = memberSlot (.ofNat q) (.ofNat y) i')
      = (p = q ∧ x = y ∧ i = i') := by
  have hn := slots_lt_size hinj (by omega)
  have word : ∀ s, s < 2 ^ 256 → (UInt256.ofNat s).toNat = s := fun s hs => by
    rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt hs]
  apply propext
  constructor
  · intro he
    obtain ⟨h₁, h₂, h₃⟩ := h.1 _ _ _ _ _ _ (by rw [word p (by omega)]; exact hp)
      (by rw [word q (by omega)]; exact hq) (by rw [word x (by omega)]; exact hx)
      (by rw [word y (by omega)]; exact hy) hi hi' he
    rw [Ratsol.UInt256.ofNat_eq_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h₁ h₂
    exact ⟨h₁, h₂, h₃⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- The slot of a member is the slot of an entry exactly when it is the first of that entry. -/
theorem member_eq_slot (hinj : MappingSlotsInjective n) (h : MemberSlotsInjective n w) (hp : p < n)
    (hq : q < n) (hx : x < 2 ^ 160) (hy : y < 2 ^ 160) (hi : i < w) :
    (memberSlot (.ofNat p) (.ofNat x) i = mappingSlot (.ofNat q) (.ofNat y))
      = (p = q ∧ x = y ∧ i = 0) := by
  rw [← memberSlot_zero, member_eq_member hinj h hp hq hx hy hi (by omega)]

theorem slot_eq_member (hinj : MappingSlotsInjective n) (h : MemberSlotsInjective n w) (hp : p < n)
    (hq : q < n) (hx : x < 2 ^ 160) (hy : y < 2 ^ 160) (hi : i < w) :
    (mappingSlot (.ofNat q) (.ofNat y) = memberSlot (.ofNat p) (.ofNat x) i)
      = (q = p ∧ y = x ∧ i = 0) := by
  rw [eq_comm (a := mappingSlot _ _), member_eq_slot hinj h hp hq hx hy hi, eq_comm (a := p),
    eq_comm (a := x)]

/-- The slot of a member is not a static slot. -/
theorem member_eq_static (hinj : MappingSlotsInjective n) (h : MemberSlotsInjective n w) (hp : p < n)
    (hj : j < n) (hx : x < 2 ^ 160) (hi : i < w) :
    (memberSlot (.ofNat p) (.ofNat x) i = .ofNat j) = False := by
  have hn := slots_lt_size hinj (by omega)
  refine eq_false fun he => ?_
  have := h.2 (.ofNat p) (.ofNat x) i
    (by rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hp)
    (by rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hx) hi
  change n ≤ (memberSlot (.ofNat p) (.ofNat x) i).toNat at this
  rw [he, Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem static_eq_member (hinj : MappingSlotsInjective n) (h : MemberSlotsInjective n w) (hp : p < n)
    (hj : j < n) (hx : x < 2 ^ 160) (hi : i < w) :
    (UInt256.ofNat j = memberSlot (.ofNat p) (.ofNat x) i) = False := by
  rw [eq_comm (a := UInt256.ofNat j)]; exact member_eq_static hinj h hp hj hx hi

end Member

/-- The sum of the entry's slot and a position, as `solc` computes the slot of a member. -/
theorem add_mappingSlot (p k : UInt256) (i : Nat) :
    (mappingSlot p k).add (.ofNat i) = memberSlot p k i := rfl

theorem add_mappingSlot' (p k : UInt256) (i : Nat) :
    (UInt256.ofNat i).add (mappingSlot p k) = memberSlot p k i :=
  Ratsol.UInt256.ext' (show UInt256.toNat _ = UInt256.toNat _ by
    rw [memberSlot, toNat_add, toNat_add, Nat.add_comm])

/-- The same from the slot of another member. -/
theorem add_memberSlot (p k : UInt256) (i j : Nat) :
    (memberSlot p k i).add (.ofNat j) = memberSlot p k (i + j) :=
  Ratsol.UInt256.ext' (show UInt256.toNat _ = UInt256.toNat _ by
    simp only [memberSlot, toNat_add, Ratsol.UInt256.toNat_ofNat]; omega)

/-- Is `ty` a collision freedom hypothesis `MappingSlotsInjective n`? -/
def isSlotsHyp (ty : Expr) : Bool := ty.isAppOfArity ``Ratsol.Layout.MappingSlotsInjective 1

/-- Is `ty` what a statement assumes of named entries `m[a][b]`? -/
def isNestedHyp (ty : Expr) : Bool :=
  ty.isAppOfArity ``Ratsol.Layout.NestedSlotApart 4 || ty.isAppOfArity ``Ratsol.Layout.NestedSlotsDistinct 6

/-- Is `ty` the hypothesis `MemberSlotsInjective n w` on the slots of the members of structs? -/
def isMembersHyp (ty : Expr) : Bool := ty.isAppOfArity ``Ratsol.Layout.MemberSlotsInjective 2

/-- The rewrite rules for each collision freedom hypothesis `h` in the local context, as `simp`
    arguments: `slot_eq_slot h`, `slot_eq_static h` and `static_eq_slot h`, and with it, those for each
    hypothesis about named entries `m[a][b]` or about the members of structs. -/
def mappingArgs : TacticM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) := withMainContext do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !isSlotsHyp (← instantiateMVars d.type) then continue
    let h := mkIdent d.userName
    out := out ++ #[← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.slot_eq_slot $h),
      ← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.slot_eq_static $h),
      ← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.static_eq_slot $h)]
    for e in ← getLCtx do
      if e.isImplementationDetail then continue
      let ty ← instantiateMVars e.type
      let k := mkIdent e.userName
      if ty.isAppOfArity ``Ratsol.Layout.NestedSlotApart 4 then
        out := out ++ #[← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.nested_eq_slot $h $k),
          ← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.slot_eq_nested $h $k),
          ← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.nested_eq_static $h $k),
          ← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.static_eq_nested $h $k)]
      else if ty.isAppOfArity ``Ratsol.Layout.NestedSlotsDistinct 6 then
        out := out ++ #[← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.nested_eq_nested $k),
          ← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.nested_eq_nested' $k)]
      else if isMembersHyp ty then
        out := out ++ #[← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.member_eq_member $h $k),
          ← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.member_eq_slot $h $k),
          ← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.slot_eq_member $h $k),
          ← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.member_eq_static $h $k),
          ← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.static_eq_member $h $k)]
  return out

/-- The rewrite rules for the entries `m[a][b]` about which the goal assumes something under a binder,
    as inside a `forall` of a specification: the hypothesis is then a side condition. None if the goal
    assumes nothing of the kind. -/
def boundNestedArgs : TacticM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) := withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  unless (goal.find? isNestedHyp).isSome do return #[]
  let mut out := #[← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.nested_eq_nested),
    ← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.nested_eq_nested')]
  for d in ← getLCtx do
    if d.isImplementationDetail || !isSlotsHyp (← instantiateMVars d.type) then continue
    let h := mkIdent d.userName
    out := out ++ #[← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.nested_eq_slot $h),
      ← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.slot_eq_nested $h),
      ← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.nested_eq_static $h),
      ← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.static_eq_nested $h)]
  return out

/-- The discharger of `vc_mapping_simp`: what is assumed of an entry `m[a][b]` can only be a
    hypothesis, and everything else is arithmetic on slots and keys. -/
elab "vc_mapping_disch" : tactic => withMainContext do
  if isNestedHyp (← instantiateMVars (← getMainTarget)) then evalTactic (← `(tactic| assumption))
  else evalTactic (← `(tactic| first | decide | vc_omega))

/-- Rewrites the conditions on mapping slots everywhere into conditions on the keys, with the
    collision freedom hypotheses of the context. Does nothing if there is none. -/
elab "vc_mapping_simp" : tactic => do
  let args ← mappingArgs
  if args.isEmpty then return
  let args := args ++ (← boundNestedArgs)
  let sep : Syntax.TSepArray [``Lean.Parser.Tactic.simpStar, ``Lean.Parser.Tactic.simpErase,
    ``Lean.Parser.Tactic.simpLemma] "," := Syntax.TSepArray.ofElems (args.map (⟨·.raw⟩))
  evalTactic (← `(tactic|
    simp (config := { contextual := true, implicitDefEqProofs := false, failIfUnchanged := false })
      (disch := vc_mapping_disch) only [$sep,*, eq_self_iff_true, ne_eq,
        not_false_eq_true, true_and, and_true, Nat.reduceEqDiff, false_and, false_implies,
        implies_true, ite_true, ite_false] at *))

/-- Splits a goal that still assumes something of an entry `m[a][b]` under a binder: the parts of its
    conjunctions and of its `if`s, each with what it binds and assumes as hypotheses. A condition such as
    `a ≠ x ∨ b ≠ y`, that one of the keys differs, decides such a part by cases, which is arithmetic for
    `vc_omega` but not a rewrite for `vc_mapping_simp`.

    Splits a conjunction with a `∀` over numbers among its parts too, and takes the numbers as variables:
    `vc_omega` reads neither. Such a part is left where a clause about every other address compares two
    packed fields, which `vc_mapping_simp` makes the same read, but with the cast to `Int` in two places.
    Leaves any other goal as it is. -/
elab "vc_split_nested" : tactic => do
  if (← getGoals).isEmpty then return
  let goal ← withMainContext do instantiateMVars (← getMainTarget)
  if (goal.find? isNestedHyp).isSome then
    evalTactic (← `(tactic| repeat' first | apply And.intro | intro _ | split))
  else if goal.isAppOfArity ``And 2 &&
      (goal.find? fun e => e.isForall && e.bindingDomain!.isConstOf ``Nat).isSome then
    evalTactic (← `(tactic| repeat' first | apply And.intro | intro _))

end Ratsol.VC
