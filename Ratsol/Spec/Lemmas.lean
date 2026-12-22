import Ratsol.Spec.Statement
import Ratsol.Yul.Storage
import Ratsol.Yul.UInt256

/-!
# Lemmas for proving translated statements

A translated statement talks about a call's outcome through `callReverted`, `storageAfter` and
`returnData`, and about storage through `slotWord`; the theorems proved by symbolic execution talk
about `revertData`, `slotAfter` and words of type `UInt256`. These lemmas connect the two.
-/

namespace Ratsol.Spec

open EvmYul EvmYul.Yul Ratsol.Yul Ratsol.Layout

/-- The outcome of a call. -/
abbrev Outcome := Except Yul.Exception (Yul.State × List Literal)

/-- A call with revert data reverted. -/
theorem callReverted_of_revertData {r : Outcome} {d : ByteArray} (h : revertData r = some d) :
    callReverted r = true := by
  rcases r with e | _
  · cases e <;> simp_all [revertData, callReverted]
  · simp [revertData] at h

/-- A call that ended with some storage did not revert. -/
theorem callReverted_of_storageAfter {r : Outcome} {σ : Storage} (h : storageAfter r = some σ) :
    callReverted r = false := by
  rcases r with e | _
  · cases e <;> simp_all [storageAfter, callReverted]
  · rfl

/-- A slot after a call that ended with storage `σ` is the slot of `σ`. -/
theorem slotAfter_of_storageAfter {r : Outcome} {σ : Storage} (h : storageAfter r = some σ)
    (k : UInt256) : slotAfter k r = some ((σ.find? k).getD (.ofNat 0)) := by
  simp [slotAfter, h]

/-- A call with a slot after it ended with some storage, holding that slot. -/
theorem storageAfter_of_slotAfter {r : Outcome} {k v : UInt256} (h : slotAfter k r = some v) :
    ∃ σ, storageAfter r = some σ ∧ (σ.find? k).getD (.ofNat 0) = v := by
  unfold slotAfter at h
  cases hs : storageAfter r <;> simp_all

/-- What two `slotAfter` facts say about the same call's storage. -/
theorem slotAfter_eq {r : Outcome} {σ : Storage} (h : storageAfter r = some σ) {k v : UInt256}
    (hk : slotAfter k r = some v) : (σ.find? k).getD (.ofNat 0) = v := by
  rw [slotAfter_of_storageAfter h] at hk; exact Option.some.inj hk

/-- A slot after a call, as the word the specification reads in the storage after it. -/
theorem slotWord_of_slotAfter {r : Outcome} {σ : Storage} (h : storageAfter r = some σ) {k v : UInt256}
    (hk : slotAfter k r = some v) : slotWord σ k = v.toNat := by
  rw [slotWord, slotAfter_eq h hk]

/-- A slot that a theorem keeps is the same after the call as before, as the specification reads it. -/
theorem slotWord_kept {r : Outcome} {σ σ' : Storage} (hσ' : storageAfter r = some σ') {k : UInt256}
    (hk : slotAfter k r = some ((σ.find? k).getD (.ofNat 0))) : slotWord σ' k = slotWord σ k :=
  slotWord_of_slotAfter hσ' hk

theorem slotWord_lt (σ : Storage) (k : UInt256) : slotWord σ k < 2 ^ 256 :=
  ((σ.find? k).getD (.ofNat 0)).val.isLt

/-- A slot word after `sstore`: the stored value at the written slot, the old word elsewhere. -/
theorem slotWord_updateStorage {τ} (acc : Account τ) (k v k' : UInt256) :
    slotWord (acc.updateStorage k v).storage k' = if k' = k then v.toNat else slotWord acc.storage k' := by
  by_cases h : k' = k
  · subst h; simp [slotWord, Account.getD_find?_updateStorage]
  · simp [h, slotWord, Account.find?_updateStorage_of_ne _ _ h]

/-- A slot word, as the `UInt256` the semantics reads. -/
theorem getD_find?_eq_slotWord (σ : Storage) (k : UInt256) :
    (σ.find? k).getD (.ofNat 0) = .ofNat (slotWord σ k) := (Ratsol.UInt256.ofNat_toNat _).symm

/-- Return data that is the word in slot `k`, as the specification reads it. -/
theorem returnData_slotWord {r : Outcome} {σ : Storage} {k : UInt256}
    (h : returnData r = some ((σ.find? k).getD (.ofNat 0)).toByteArray) :
    returnData r = some (UInt256.ofNat (slotWord σ k)).toByteArray := by
  rw [h, getD_find?_eq_slotWord]

/-- The empty storage reads 0 everywhere. -/
@[simp] theorem slotWord_empty (k : UInt256) : slotWord ∅ k = 0 := rfl

/-- `msg.value` is 0 exactly when it is the word 0. -/
theorem toNat_eq_zero_iff (v : UInt256) : v.toNat = 0 ↔ v = .ofNat 0 := by
  constructor
  · intro h; exact Ratsol.UInt256.ext' (by rw [Ratsol.UInt256.val_ofNat]; exact h)
  · rintro rfl; rfl

/-- `msg.value != 0`, as the theorems state it. -/
theorem value_ne_zero {v : UInt256} (h : (v.toNat : Int) ≠ 0) : v ≠ .ofNat 0 :=
  fun e => h (by rw [e]; rfl)

/-- `!(msg.value != 0)`: the call has no value, as the theorems write it. -/
theorem value_eq_zero {v : UInt256} (h : ¬(v.toNat : Int) ≠ 0) : v = ⟨0⟩ :=
  (toNat_eq_zero_iff v).1 (by omega)

/-- An address is determined by its number. -/
theorem addr_eq_of_val {a b : AccountAddress} (h : a.val = b.val) : a = b := Fin.ext h

/-- A number below `2^256`, as a word and back. -/
theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 256) : (UInt256.ofNat n).toNat = n := by
  rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The address with number `b`: a `forall (address b)` ranges over these. -/
def addrOf (b : Nat) (hb : b < 2 ^ 160) : AccountAddress :=
  ⟨b, by have hA : AccountAddress.size = 2 ^ 160 := by decide
         omega⟩

@[simp] theorem addrOf_val (b : Nat) (hb : b < 2 ^ 160) : (addrOf b hb).val = b := rfl

/-- An entry of the mapping at slot `p` that a theorem keeps for every address `o` with `P o` is the
same after the call as before, as the specification reads it. -/
theorem entry_kept {r : Outcome} {σ σ' : Storage} (hσ' : storageAfter r = some σ') (p : Nat)
    (P : AccountAddress → Prop)
    (keep : ∀ o : AccountAddress, P o → slotAfter (mappingSlot (.ofNat p) (.ofNat o.val)) r
      = some ((σ.find? (mappingSlot (.ofNat p) (.ofNat o.val))).getD (.ofNat 0)))
    (b : Nat) (hb : b < 2 ^ 160) (hP : P (addrOf b hb)) :
    (slotWord σ' (mappingSlot (.ofNat p) (.ofNat b)) : Int) = slotWord σ (mappingSlot (.ofNat p) (.ofNat b)) := by
  rw [show b = (addrOf b hb).val from rfl, slotWord_of_slotAfter hσ' (keep _ hP)]; rfl

/-- `cond c a b`, as `if`. -/
theorem cond_eq_if (c : Prop) [Decidable c] (a b : Int) : cond c a b = if c then a else b := by
  by_cases h : c <;> simp [cond, h]

/-- `Meets` from a proof of each translated statement. -/
theorem meets_of_translate {i : Interface} {code : Ast.YulContract} {text : String}
    {ts : List (String × Prop)} (h : translate i code text = .ok ts) (hs : ∀ t ∈ ts, t.2) :
    Meets i code text := by
  unfold Meets; rw [h]; exact hs

/-- Not `Meets`, from one translated statement that fails. -/
theorem not_meets_of_translate {i : Interface} {code : Ast.YulContract} {text : String}
    {ts : List (String × Prop)} (h : translate i code text = .ok ts) {t : String × Prop} (ht : t ∈ ts)
    (hf : ¬ t.2) : ¬ Meets i code text := by
  unfold Meets; rw [h]; exact fun hs => hf (hs t ht)

/-- An address is determined by its number, as the specification compares them. -/
theorem addrOf_ne {b : Nat} (hb : b < 2 ^ 160) {a : AccountAddress} (h : (b : Int) ≠ a.val) : addrOf b hb ≠ a :=
  fun he => h (by rw [← he]; rfl)

/-- The number of the address `ofUInt256 n`, for `n` below `2^160`. -/
theorem ofUInt256_ofNat_val {n : Nat} (hn : n < 2 ^ 160) : (AccountAddress.ofUInt256 (.ofNat n)).val = n := by
  have hA : AccountAddress.size = 2 ^ 160 := by decide
  rw [AccountAddress.ofUInt256, Fin.val_ofNat, hA, Nat.mod_mod, Ratsol.UInt256.val_ofNat,
    Nat.mod_eq_of_lt (show n < 2 ^ 256 by omega), Nat.mod_eq_of_lt hn]

end Ratsol.Spec
