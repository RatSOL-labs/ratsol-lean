import Ratsol.VC.Mapping

/-!
# Mapping slots under collision freedom

With `hinj : MappingSlotsInjective n`, a comparison of two mapping slots is a comparison of the keys,
and a mapping slot is not a static slot, for mappings at slots below `n` and keys that fit in an
address. `vc_mapping_simp` rewrites with these everywhere, and takes the bounds of the keys from the
context, from the types of addresses, or from the hypotheses of an implication in the goal.
-/

namespace RatsolTest.VC

open EvmYul Ratsol.Layout

example (hinj : MappingSlotsInjective 1) (a b : AccountAddress) :
    (mappingSlot (.ofNat 0) (.ofNat a.val) = mappingSlot (.ofNat 0) (.ofNat b.val)) = (a.val = b.val) := by
  rw [Ratsol.VC.slot_eq_slot hinj (by decide) (by decide) (by vc_omega) (by vc_omega)]
  simp

-- two mappings
example (hinj : MappingSlotsInjective 2) (x y : Nat) (hx : x < 2 ^ 160) (hy : y < 2 ^ 160) :
    mappingSlot (.ofNat 0) (.ofNat x) ≠ mappingSlot (.ofNat 1) (.ofNat y) := by
  rw [ne_eq, Ratsol.VC.slot_eq_slot hinj (by decide) (by decide) hx hy]
  simp

-- a static slot, on either side
example (hinj : MappingSlotsInjective 3) (a : AccountAddress) :
    mappingSlot (.ofNat 0) (.ofNat a.val) ≠ .ofNat 2 ∧ .ofNat 1 ≠ mappingSlot (.ofNat 0) (.ofNat a.val) := by
  vc_mapping_simp

-- every other address, as in a statement that the other balances are kept
example (hinj : MappingSlotsInjective 1) (c : AccountAddress) (f : UInt256 → Nat) :
    ∀ x < 2 ^ 160, ¬x = c.val →
      mappingSlot (.ofNat 0) (.ofNat x) = mappingSlot (.ofNat 0) (.ofNat c.val) → f (.ofNat 0) = 1 := by
  vc_mapping_simp

-- a key that may not fit in an address is not rewritten
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
example (hinj : MappingSlotsInjective 1) (x : Nat) (P : Prop) (hp : P)
    (h : mappingSlot (.ofNat 0) (.ofNat x) = mappingSlot (.ofNat 0) (.ofNat 0)) : P := by
  vc_mapping_simp
  have _ : mappingSlot (.ofNat 0) (.ofNat x) = mappingSlot (.ofNat 0) (.ofNat 0) := h
  exact hp

-- an entry of a mapping inside a mapping, with what a statement assumes of it
example (hinj : MappingSlotsInjective 2) (a b : AccountAddress) (x : Nat) (hx : x < 2 ^ 160)
    (h : NestedSlotApart 2 1 a.val b.val) :
    let slot := mappingSlot (mappingSlot (.ofNat 1) (.ofNat a.val)) (.ofNat b.val)
    slot ≠ .ofNat 1 ∧ .ofNat 0 ≠ slot ∧ slot ≠ mappingSlot (.ofNat 0) (.ofNat x)
      ∧ mappingSlot (.ofNat 1) (.ofNat x) ≠ slot := by
  intro slot
  simp only [slot]
  vc_mapping_simp

-- two such entries, with the hypothesis in either order
set_option linter.unusedVariables false in
example (hinj : MappingSlotsInjective 1) (a b c : AccountAddress)
    (h : NestedSlotsDistinct 0 a.val b.val 0 c.val b.val) (hac : ¬a.val = c.val) :
    let slot x := mappingSlot (mappingSlot (.ofNat 0) (.ofNat x)) (.ofNat b.val)
    slot a.val ≠ slot c.val ∧ slot c.val ≠ slot a.val := by
  intro slot
  simp only [slot]
  vc_mapping_simp
  omega

-- every other entry, with what is assumed of it under the binders
set_option linter.unusedVariables false in
example (hinj : MappingSlotsInjective 1) (c d : AccountAddress) :
    ∀ x < 2 ^ 160, ∀ y < 2 ^ 160, NestedSlotsDistinct 0 x y 0 c.val d.val → ¬x = c.val →
      mappingSlot (mappingSlot (.ofNat 0) (.ofNat x)) (.ofNat y)
        ≠ mappingSlot (mappingSlot (.ofNat 0) (.ofNat c.val)) (.ofNat d.val) := by
  vc_mapping_simp

-- nothing is known of an entry the statement assumes nothing about
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
example (hinj : MappingSlotsInjective 1) (a b : AccountAddress) (P : Prop) (hp : P)
    (h : mappingSlot (mappingSlot (.ofNat 0) (.ofNat a.val)) (.ofNat b.val) = .ofNat 0) : P := by
  vc_mapping_simp
  have _ : mappingSlot (mappingSlot (.ofNat 0) (.ofNat a.val)) (.ofNat b.val) = .ofNat 0 := h
  exact hp

-- without a collision freedom hypothesis, nothing changes
set_option linter.unusedTactic false in
example (a b : AccountAddress) (f : Prop → Nat) :
    f (mappingSlot (.ofNat 0) (.ofNat a.val) = mappingSlot (.ofNat 0) (.ofNat b.val))
      = f (mappingSlot (.ofNat 0) (.ofNat a.val) = mappingSlot (.ofNat 0) (.ofNat b.val)) := by
  vc_mapping_simp
  rfl

-- the members of a struct in a mapping: another member, the same one of another entry, the entry's
-- first slot, one of another mapping and a static slot
example (hinj : MappingSlotsInjective 2) (hmembers : MemberSlotsInjective 2 3) (a b : AccountAddress)
    (hab : ¬a.val = b.val) :
    let slot p (a : AccountAddress) := memberSlot (.ofNat p) (.ofNat a.val)
    slot 0 a 1 ≠ slot 0 a 2 ∧ slot 0 a 1 ≠ slot 0 b 1 ∧ slot 0 a 1 ≠ mappingSlot (.ofNat 0) (.ofNat a.val)
      ∧ mappingSlot (.ofNat 1) (.ofNat b.val) ≠ slot 0 b 2 ∧ slot 0 a 1 ≠ .ofNat 1
      ∧ .ofNat 0 ≠ slot 1 b 2 := by
  intro slot
  simp only [slot]
  vc_mapping_simp
  omega

-- a position past the struct's last slot is not rewritten
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
example (hinj : MappingSlotsInjective 1) (hmembers : MemberSlotsInjective 1 2) (a : AccountAddress)
    (P : Prop) (hp : P) (h : memberSlot (.ofNat 0) (.ofNat a.val) 2 = .ofNat 0) : P := by
  vc_mapping_simp
  have _ : memberSlot (.ofNat 0) (.ofNat a.val) 2 = .ofNat 0 := h
  exact hp

end RatsolTest.VC
