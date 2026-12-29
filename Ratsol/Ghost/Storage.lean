import Ratsol.Ghost.Sum
import Ratsol.VC.Mapping

/-!
# Sums over a mapping after `sstore`

A call changes storage with `sstore`, which the semantics carries out as `Account.updateStorage`.
These lemmas say what one write does to the sum of a mapping (`mappingSum`), read as the
specification reads storage (`slotWord`), under the collision freedom hypothesis
`MappingSlotsInjective n` for a contract with `n` static slots, a mapping `m` at slot `p < n` and
address keys:

- `mappingSum_updateStorage_entry`: writing `v` to `m[x]` adds `v - m[x]` to the sum of `m` (as an
  integer, so that the old value may be larger);
- `mappingSum_updateStorage_other`: writing to an entry of another mapping leaves it unchanged;
- `mappingSum_updateStorage_static`: so does writing to a static slot;
- `mappingSum_updateStorage_nested`: and so does writing to an entry `m'[a][b]` of a mapping inside a
  mapping that is known to be apart from the entries of `m` (`NestedSlotApart`);
- `mappingSum_updateStorage_member`: and so does writing to a slot after the first of a struct `m'[x]`,
  under `MemberSlotsInjective n w`.

A write to any other slot is not covered: the slot of a mapping with keys that are not addresses,
or a slot that the hypothesis says nothing about, could be an entry of `m`.
-/

namespace Ratsol.Ghost

open EvmYul Ratsol.Layout Ratsol.Spec Ratsol.VC

/-- The slot of an address-keyed entry is not the slot of another entry of the same mapping. -/
private theorem entry_slot_ne {n p x a : Nat} (hinj : MappingSlotsInjective n) (hp : p < n)
    (hx : x < 2 ^ 160) (ha : a < 2 ^ 160) (hax : a ≠ x) :
    mappingSlot (.ofNat p) (.ofNat a) ≠ mappingSlot (.ofNat p) (.ofNat x) := by
  rw [ne_eq, slot_eq_slot hinj hp hp ha hx]; omega

/-- Writing `v` to `m[x]` adds `v - m[x]` to the sum of `m`. -/
theorem mappingSum_updateStorage_entry {τ} {n p x : Nat} (hinj : MappingSlotsInjective n)
    (hp : p < n) (hx : x < 2 ^ 160) (acc : Account τ) (v : UInt256) :
    (mappingSum (slotWord (acc.updateStorage (mappingSlot (.ofNat p) (.ofNat x)) v).storage) p : Int)
      = mappingSum (slotWord acc.storage) p - slotWord acc.storage (mappingSlot (.ofNat p) (.ofNat x))
        + v.toNat := by
  have h := mappingSum_update (p := p) (w := slotWord acc.storage)
    (w' := slotWord (acc.updateStorage (mappingSlot (.ofNat p) (.ofNat x)) v).storage) hx
    fun a ha hax => by
      simp only [entry, slotWord_updateStorage, entry_slot_ne hinj hp hx ha hax, ite_false]
  simp only [entry, slotWord_updateStorage, ite_true] at h
  omega

/-- Writing to an entry of another mapping leaves the sum of `m` unchanged. -/
theorem mappingSum_updateStorage_other {τ} {n p q x : Nat} (hinj : MappingSlotsInjective n)
    (hp : p < n) (hq : q < n) (hqp : q ≠ p) (hx : x < 2 ^ 160) (acc : Account τ) (v : UInt256) :
    mappingSum (slotWord (acc.updateStorage (mappingSlot (.ofNat q) (.ofNat x)) v).storage) p
      = mappingSum (slotWord acc.storage) p :=
  mappingSum_congr fun a ha => by
    simp only [entry, slotWord_updateStorage, slot_eq_slot hinj hp hq ha hx, Ne.symm hqp, false_and,
      ite_false]

/-- Writing to a static slot leaves the sum of `m` unchanged. -/
theorem mappingSum_updateStorage_static {τ} {n p j : Nat} (hinj : MappingSlotsInjective n)
    (hp : p < n) (hj : j < n) (acc : Account τ) (v : UInt256) :
    mappingSum (slotWord (acc.updateStorage (.ofNat j) v).storage) p
      = mappingSum (slotWord acc.storage) p :=
  mappingSum_congr fun a ha => by
    simp only [entry, slotWord_updateStorage, slot_eq_static hinj hp hj ha, ite_false]

/-- Writing to a named entry `m'[a][b]` leaves the sum of `m` unchanged. -/
theorem mappingSum_updateStorage_nested {τ} {n p q a b : Nat} (hinj : MappingSlotsInjective n)
    (hp : p < n) (h : NestedSlotApart n q a b) (acc : Account τ) (v : UInt256) :
    mappingSum (slotWord (acc.updateStorage
        (mappingSlot (mappingSlot (.ofNat q) (.ofNat a)) (.ofNat b)) v).storage) p
      = mappingSum (slotWord acc.storage) p :=
  mappingSum_congr fun x hx => by
    simp only [entry, slotWord_updateStorage, slot_eq_nested hinj h hp hx, ite_false]

/-- Writing to a member of the struct `m'[x]` past its first slot leaves the sum of `m` unchanged. -/
theorem mappingSum_updateStorage_member {τ} {n w p q x i : Nat} (hinj : MappingSlotsInjective n)
    (h : MemberSlotsInjective n w) (hp : p < n) (hq : q < n) (hx : x < 2 ^ 160) (hi : i < w) (hi' : i ≠ 0)
    (acc : Account τ) (v : UInt256) :
    mappingSum (slotWord (acc.updateStorage (memberSlot (.ofNat q) (.ofNat x) i) v).storage) p
      = mappingSum (slotWord acc.storage) p :=
  mappingSum_congr fun a ha => by
    simp only [entry, slotWord_updateStorage, slot_eq_member hinj h hq hp hx ha hi, hi', and_false,
      ite_false]

end Ratsol.Ghost
