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
`RBMap.find?_erase_self` (the erased key) and `RBMap.find?_erase_of_ne` (any other key) are proved here.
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

/-- Words that compare as equal are equal. -/
theorem UInt256.eq_of_compare {a b : UInt256} (h : compare a b = .eq) : a = b := by
  rw [UInt256.compare_eq] at h
  cases a; cases b
  exact congrArg _ (Fin.ext (Nat.compare_eq_eq.1 h))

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

/-- An address compared with itself: the account of a contract whose address is not known. -/
theorem AccountAddress.compare_self (a : AccountAddress) : compare a a = .eq := by
  rw [AccountAddress.compare_eq]
  exact Nat.compare_eq_eq.2 rfl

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

/-! ## Reading another slot after `erase` -/

open RBTree in
/-- `append`, which `del` uses to remove a node, keeps the elements in order. -/
theorem RBNode.append_toList {α} (l r : RBNode α) : (l.append r).toList = l.toList ++ r.toList := by
  fun_induction RBNode.append l r with
  | case3 _ _ _ _ y d _ _ _ hbc ih | case5 _ _ _ _ y d _ _ _ hbc ih =>
    rw [hbc, RBNode.toList_node] at ih
    have h := congrArg (· ++ y :: d.toList) ih
    simp only [List.append_assoc, List.cons_append] at h
    simp only [RBNode.toList_node, List.append_assoc, List.cons_append, h]
  | _ => simp_all


open RBTree in
/-- `del` keeps every element that is not at the cut. -/
theorem RBNode.mem_del_of_mem {α} {cut : α → Ordering} {y : α} :
    ∀ {t : RBNode α}, y ∈ t → cut y ≠ .eq → y ∈ t.del cut
  | .nil, h, _ => by simp at h
  | .node c a x b, h, hy => by
    rw [← RBNode.mem_toList] at h ⊢
    simp only [RBNode.toList_node, List.mem_append, List.mem_cons] at h
    unfold RBNode.del
    split
    · have ih := fun h => RBNode.mem_del_of_mem (cut := cut) (t := a) h hy
      split <;> simp only [RBNode.balLeft_toList, RBNode.toList_node, List.mem_append, List.mem_cons,
        RBNode.mem_toList] <;> rcases h with h | h | h <;> simp_all
    · have ih := fun h => RBNode.mem_del_of_mem (cut := cut) (t := b) h hy
      split <;> simp only [RBNode.balRight_toList, RBNode.toList_node, List.mem_append, List.mem_cons,
        RBNode.mem_toList] <;> rcases h with h | h | h <;> simp_all
    · rename_i hx
      rw [RBNode.append_toList, List.mem_append]
      rcases h with h | h | h
      · exact .inl h
      · subst h; exact absurd hx hy
      · exact .inr h

open RBTree in
/-- `del` adds no element. -/
theorem RBNode.mem_of_mem_del {α} {cut : α → Ordering} {y : α} :
    ∀ {t : RBNode α}, y ∈ t.del cut → y ∈ t
  | .nil, h => by simp [RBNode.del] at h
  | .node c a x b, h => by
    rw [← RBNode.mem_toList] at h ⊢
    simp only [RBNode.toList_node, List.mem_append, List.mem_cons]
    unfold RBNode.del at h
    split at h
    · have ih := fun h => RBNode.mem_of_mem_del (cut := cut) (y := y) (t := a) h
      split at h <;> simp only [RBNode.balLeft_toList, RBNode.toList_node, List.mem_append, List.mem_cons,
        RBNode.mem_toList] at h <;> rcases h with h | h | h <;> simp_all
    · have ih := fun h => RBNode.mem_of_mem_del (cut := cut) (y := y) (t := b) h
      split at h <;> simp only [RBNode.balRight_toList, RBNode.toList_node, List.mem_append, List.mem_cons,
        RBNode.mem_toList] at h <;> rcases h with h | h | h <;> simp_all
    · rw [RBNode.append_toList, List.mem_append] at h
      rcases h with h | h
      · exact .inl h
      · exact .inr (.inr h)


open RBTree in
/-- Erasing one key leaves the value of any other key. -/
theorem RBMap.find?_erase_of_ne {α β} {cmp : α → α → Ordering} [Std.TransCmp cmp]
    (t : RBMap α β cmp) {k k' : α} (h : cmp k' k ≠ .eq) : (t.erase k).find? k' = t.find? k' := by
  unfold RBMap.find? RBMap.findEntry?
  congr 1
  refine Option.ext fun u => RBSet.findP?_some.trans <| .trans ?_ RBSet.findP?_some.symm
  unfold RBMap.erase RBSet.erase RBSet.toList RBNode.erase
  rw [RBNode.setBlack_toList, RBNode.mem_toList, RBNode.mem_toList]
  constructor
  · rintro ⟨hu, he⟩; exact ⟨RBNode.mem_of_mem_del hu, he⟩
  · rintro ⟨hu, he⟩
    refine ⟨RBNode.mem_del_of_mem hu fun hk => h ?_, he⟩
    exact Std.TransCmp.eq_trans he (Std.OrientedCmp.eq_symm hk)

/-- `compare` on `UInt256` is `.eq` only for equal words. -/
theorem UInt256.compare_ne {a b : UInt256} (h : a ≠ b) : compare a b ≠ .eq := by
  rw [UInt256.compare_eq]
  intro he
  exact h (Ratsol.UInt256.ext' (Nat.compare_eq_eq.1 he))

/-- `sstore` at one slot leaves every other slot as it was, zero value included. -/
theorem Account.find?_updateStorage_of_ne {τ} (acc : Account τ) {k k' : UInt256} (v : UInt256)
    (h : k' ≠ k) : (acc.updateStorage k v).storage.find? k' = acc.storage.find? k' := by
  by_cases hv : v = UInt256.ofNat 0
  · subst hv
    rw [Account.updateStorage_zero]
    exact RBMap.find?_erase_of_ne _ (UInt256.compare_ne h)
  · rw [Account.updateStorage_of_ne _ _ _ hv]
    exact RBTree.RBMap.find?_insert_of_ne _ (UInt256.compare_ne h)

/-- `sstore` changes only the storage of the account: its code stays, so a Yul function called after
a write is still found in the contract's function table. -/
@[simp] theorem Account.code_updateStorage {τ} (acc : Account τ) (k v : UInt256) :
    (acc.updateStorage k v).code = acc.code := by
  unfold Account.updateStorage
  split <;> rfl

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
