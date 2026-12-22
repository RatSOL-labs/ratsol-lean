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

-- without a collision freedom hypothesis, nothing changes
set_option linter.unusedTactic false in
example (a b : AccountAddress) (f : Prop → Nat) :
    f (mappingSlot (.ofNat 0) (.ofNat a.val) = mappingSlot (.ofNat 0) (.ofNat b.val))
      = f (mappingSlot (.ofNat 0) (.ofNat a.val) = mappingSlot (.ofNat 0) (.ofNat b.val)) := by
  vc_mapping_simp
  rfl

end RatsolTest.VC
