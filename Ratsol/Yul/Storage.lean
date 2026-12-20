import EvmYul.Maps.AccountMap
import EvmYul.State.AccountOps
import Ratsol.Yul.UInt256

/-!
# Comparators for storage and account maps

EVMYulLean keeps storage in `RBTree.RBMap UInt256 UInt256 compare` and accounts in an `RBMap`
keyed by `AccountAddress` (both from batteries-recycling). Its lookup-after-insert lemmas
(`RBMap.find?_insert` and friends) need `Std.TransCmp` for the comparator, which EVMYulLean does not
provide. These instances let `simp` read a slot back after `sstore` on symbolic storage.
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

/-- Reading a slot right after writing it, for any storage. -/
example (σ : Storage) (v : UInt256) : (σ.insert (UInt256.ofNat 0) v).find? (UInt256.ofNat 0) = some v := by
  simp [RBTree.RBMap.find?_insert]

/-- Writing one slot leaves another unchanged, for any storage. -/
example (σ : Storage) (v : UInt256) : (σ.insert (UInt256.ofNat 1) v).find? (UInt256.ofNat 0) = σ.find? (UInt256.ofNat 0) := by
  simp [RBTree.RBMap.find?_insert]

end Ratsol.Yul
