import EvmYul.Maps.AccountMap
import EvmYul.State.AccountOps
import Ratsol.Yul.UInt256

/-!
# Comparators for storage and account maps

EVMYulLean keeps storage in `RBTree.RBMap UInt256 UInt256 compare` and accounts in an `RBMap`
keyed by `AccountAddress` (both from batteries-recycling). Its lookup-after-insert lemmas
(`RBMap.find?_insert` and friends) need `Std.TransCmp` for the comparator, which EVMYulLean does not
provide. These instances let `simp` read a slot back after `sstore` on symbolic storage.

`sstore` of 0 erases the slot instead. batteries-recycling has no lemma for `find?` after `erase`, so
`RBMap.find?_erase_self` is proved here.
-/

namespace Ratsol.Yul

open EvmYul

/-- The derived `compare` on `UInt256` is `compare` on the underlying natural numbers. -/
theorem UInt256.compare_eq (a b : UInt256) : compare a b = compare a.val.val b.val.val := by
  cases a with
  | mk a =>
  cases b with
  | mk b =>
  show (compare a b).then .eq = _
  have : compare a b = compare a.val b.val := rfl
  rw [this]; cases compare a.val b.val <;> rfl

instance UInt256.transCmp : Std.TransCmp (compare : UInt256 → UInt256 → Ordering) where
  eq_swap {a b} := by rw [UInt256.compare_eq, UInt256.compare_eq]; exact Std.OrientedCmp.eq_swap
  isLE_trans {a b c} h₁ h₂ := by
    rw [UInt256.compare_eq] at *; exact Std.TransCmp.isLE_trans h₁ h₂

/-- `compare` on literals, for `simp`. -/
@[simp] theorem UInt256.compare_ofNat (a b : Nat) :
    compare (UInt256.ofNat a) (UInt256.ofNat b) = compare (a % 2 ^ 256) (b % 2 ^ 256) :=
  UInt256.compare_eq _ _

/-- EVMYulLean's `Ord AccountAddress` compares the underlying natural numbers. -/
theorem AccountAddress.compare_eq (a b : AccountAddress) : compare a b = compare a.val b.val := rfl

instance AccountAddress.transCmp : Std.TransCmp (compare : AccountAddress → AccountAddress → Ordering) where
  eq_swap {a b} := by rw [AccountAddress.compare_eq, AccountAddress.compare_eq]; exact Std.OrientedCmp.eq_swap
  isLE_trans {a b c} h₁ h₂ := by
    rw [AccountAddress.compare_eq] at *; exact Std.TransCmp.isLE_trans h₁ h₂

/-- `sstore` of a non-zero value is an `insert` (a zero value erases the slot). -/
theorem Account.updateStorage_of_ne {τ} (acc : Account τ) (k v : UInt256) (h : v ≠ UInt256.ofNat 0) :
    acc.updateStorage k v = { acc with storage := acc.storage.insert k v } := by
  unfold Account.updateStorage
  have hb : (v == (Inhabited.default : UInt256)) = false := by
    cases v with
    | mk x =>
      show decide (x = (0 : Fin UInt256.size)) = false
      apply decide_eq_false
      intro hx; apply h; subst hx; rfl
  simp only [hb, Bool.false_eq_true, ite_false]

/-- `sstore` of zero erases the slot. -/
theorem Account.updateStorage_zero {τ} (acc : Account τ) (k : UInt256) :
    acc.updateStorage k (UInt256.ofNat 0) = { acc with storage := acc.storage.erase k } := by
  unfold Account.updateStorage
  rfl

/-! ## Reading a slot after `erase` -/

open RBTree in
/-- After `del cut`, no element of an ordered tree is at the cut. -/
theorem del_cut_ne {α} {cmp : α → α → Ordering} {cut : α → Ordering} [Std.TransCmp cmp]
    [RBNode.IsStrictCut cmp cut] :
    ∀ {t : RBNode α}, t.Ordered cmp → (t.del cut).All (fun x => cut x ≠ .eq)
  | .nil, _ => by simp [RBNode.del]
  | .node c a y b, ⟨ay, yb, ha, hb⟩ => by
    unfold RBNode.del
    split
    · rename_i hy
      have hb' : b.All (fun x => cut x ≠ .eq) :=
        yb.imp fun h => by rw [RBNode.IsCut.lt_trans (RBNode.cmpLT_iff.1 h) hy]; decide
      split
      · exact (del_cut_ne ha).balLeft (by rw [hy]; decide) hb'
      · exact ⟨show cut y ≠ .eq by rw [hy]; decide, del_cut_ne ha, hb'⟩
    · rename_i hy
      have ha' : a.All (fun x => cut x ≠ .eq) :=
        ay.imp fun h => by rw [RBNode.IsCut.gt_trans (RBNode.cmpLT_iff.1 h) hy]; decide
      split
      · exact ha'.balRight (by rw [hy]; decide) (del_cut_ne hb)
      · exact ⟨show cut y ≠ .eq by rw [hy]; decide, ha', del_cut_ne hb⟩
    · rename_i hy
      apply RBNode.All.append
      · exact ay.imp fun {x} h => by
          rw [← RBNode.IsStrictCut.exact (cmp := cmp) hy, Std.OrientedCmp.gt_iff_lt.2 (RBNode.cmpLT_iff.1 h)]
          decide
      · exact yb.imp fun {x} h => by
          rw [← RBNode.IsStrictCut.exact (cmp := cmp) hy, RBNode.cmpLT_iff.1 h]
          decide

open RBTree in
/-- Reading a key right after erasing it gives nothing. -/
theorem RBMap.find?_erase_self {α β} {cmp : α → α → Ordering} [Std.TransCmp cmp]
    (t : RBMap α β cmp) (k : α) : (t.erase k).find? k = none := by
  unfold RBMap.find? RBMap.findEntry? RBSet.findP? RBMap.erase RBSet.erase RBNode.erase
  cases h : RBNode.find? (cmp k ·.1) (RBNode.del (cmp k ·.1) t.1).setBlack with
  | none => rfl
  | some x =>
    exfalso
    have hx := RBNode.find?_some_mem (show x ∈ RBNode.find? _ _ from h)
    have he := RBNode.find?_some_eq_eq (show x ∈ RBNode.find? _ _ from h)
    rw [← RBNode.mem_toList, RBNode.setBlack_toList, RBNode.mem_toList] at hx
    exact RBNode.All_def.1 (del_cut_ne t.2.out.1) x hx he

/-- Reading a slot right after `sstore` gives the stored value, zero included (an erased slot reads
as 0). -/
theorem Account.getD_find?_updateStorage {τ} (acc : Account τ) (k v : UInt256) :
    ((acc.updateStorage k v).storage.find? k).getD (UInt256.ofNat 0) = v := by
  by_cases hv : v = UInt256.ofNat 0
  · subst hv
    rw [Account.updateStorage_zero, RBMap.find?_erase_self, Option.getD_none]
  · rw [Account.updateStorage_of_ne _ _ _ hv]
    simp [RBTree.RBMap.find?_insert]

/-- Reading a slot right after writing it, for any storage. -/
example (σ : Storage) (v : UInt256) : (σ.insert (UInt256.ofNat 0) v).find? (UInt256.ofNat 0) = some v := by
  simp [RBTree.RBMap.find?_insert]

/-- Writing one slot leaves another unchanged, for any storage. -/
example (σ : Storage) (v : UInt256) : (σ.insert (UInt256.ofNat 1) v).find? (UInt256.ofNat 0) = σ.find? (UInt256.ofNat 0) := by
  simp [RBTree.RBMap.find?_insert]

end Ratsol.Yul
