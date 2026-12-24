import Ratsol.Ghost.Storage

/-!
# Tests for sums over a mapping

`sumBelow` computes what it says on small numbers, and the `sstore` lemmas show that a transfer
between two different addresses (one entry decreased, another increased by the same amount, in two
writes) leaves the sum of the mapping unchanged, while a write to a static slot or to another
mapping does not touch it.
-/

namespace RatsolTest.Ghost

open EvmYul Ratsol.Layout Ratsol.Spec Ratsol.Ghost

example : sumBelow (fun a => a) 5 = 10 := by decide

/-- The slot of the entry of `a` in the mapping at slot 0. -/
local notation "slot " a:max => mappingSlot (UInt256.ofNat 0) (UInt256.ofNat a)

/-- A transfer of `amt` from `a` to `b ≠ a` keeps the sum of the mapping at slot 0. -/
example {τ} (hinj : MappingSlotsInjective 2) (acc : Account τ) {a b amt : Nat} (ha : a < 2 ^ 160)
    (hb : b < 2 ^ 160) (hab : a ≠ b) (henough : amt ≤ slotWord acc.storage (slot a))
    (hfits : slotWord acc.storage (slot b) + amt < 2 ^ 256) :
    let acc₁ := acc.updateStorage (slot a) (.ofNat (slotWord acc.storage (slot a) - amt))
    let acc₂ := acc₁.updateStorage (slot b) (.ofNat (slotWord acc₁.storage (slot b) + amt))
    mappingSum (slotWord acc₂.storage) 0 = mappingSum (slotWord acc.storage) 0 := by
  intro acc₁ acc₂
  have h₁ := mappingSum_updateStorage_entry (p := 0) hinj (by decide) ha acc
    (.ofNat (slotWord acc.storage (slot a) - amt))
  have h₂ := mappingSum_updateStorage_entry (p := 0) hinj (by decide) hb acc₁
    (.ofNat (slotWord acc₁.storage (slot b) + amt))
  have hb₁ : slotWord acc₁.storage (slot b) = slotWord acc.storage (slot b) := by
    simp only [acc₁, slotWord_updateStorage, Ratsol.VC.slot_eq_slot (p := 0) (q := 0) hinj (by decide) (by decide) hb ha,
      Ne.symm hab, and_false, ite_false]
  have hlt := slotWord_lt acc.storage (slot a)
  rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h₁
  rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h₂
  simp only [acc₂, acc₁] at h₁ h₂ hb₁ ⊢
  omega

/-- Writes to a static slot and to another mapping leave the sum of the mapping at slot 0 alone. -/
example {τ} (hinj : MappingSlotsInjective 3) (acc : Account τ) {x : Nat} (hx : x < 2 ^ 160)
    (v w : UInt256) :
    mappingSum (slotWord ((acc.updateStorage (.ofNat 2) v).updateStorage
      (mappingSlot (.ofNat 1) (.ofNat x)) w).storage) 0 = mappingSum (slotWord acc.storage) 0 := by
  rw [mappingSum_updateStorage_other hinj (by decide) (by decide) (by decide) hx,
    mappingSum_updateStorage_static hinj (by decide) (by decide)]

end RatsolTest.Ghost
