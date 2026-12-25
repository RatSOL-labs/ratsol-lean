import Ratsol.Layout.Mapping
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

`vc_mapping_simp` rewrites with them everywhere in the goal and the hypotheses, using the hypotheses
of implications in the goal for the side conditions (`∀ a < 2 ^ 160, …`, as in a statement about every
other address). The slots of two different mappings give `2 = 1 ∧ x = y`, which it reduces to `False`:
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

/-- Is `ty` a collision freedom hypothesis `MappingSlotsInjective n`? -/
def isSlotsHyp (ty : Expr) : Bool := ty.isAppOfArity ``Ratsol.Layout.MappingSlotsInjective 1

/-- The rewrite rules `slot_eq_slot h`, `slot_eq_static h` and `static_eq_slot h` for each collision
    freedom hypothesis `h` in the local context, as `simp` arguments. -/
def mappingArgs : TacticM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) := withMainContext do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !isSlotsHyp (← instantiateMVars d.type) then continue
    let h := mkIdent d.userName
    out := out ++ #[← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.slot_eq_slot $h),
      ← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.slot_eq_static $h),
      ← `(Lean.Parser.Tactic.simpLemma| Ratsol.VC.static_eq_slot $h)]
  return out

/-- Rewrites the conditions on mapping slots everywhere into conditions on the keys, with the
    collision freedom hypotheses of the context. Does nothing if there is none. -/
elab "vc_mapping_simp" : tactic => do
  let args ← mappingArgs
  if args.isEmpty then return
  let sep : Syntax.TSepArray [``Lean.Parser.Tactic.simpStar, ``Lean.Parser.Tactic.simpErase,
    ``Lean.Parser.Tactic.simpLemma] "," := Syntax.TSepArray.ofElems (args.map (⟨·.raw⟩))
  evalTactic (← `(tactic|
    simp (config := { contextual := true, implicitDefEqProofs := false, failIfUnchanged := false })
      (disch := first | decide | vc_omega) only [$sep,*, eq_self_iff_true, ne_eq,
        not_false_eq_true, true_and, and_true, Nat.reduceEqDiff, false_and, false_implies,
        implies_true, ite_true, ite_false] at *))

end Ratsol.VC
