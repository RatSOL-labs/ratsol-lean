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

/-- The word of a name after `setimmutable`: the value set, or the word it had for another name. -/
theorem slotWord_insert (σ : Storage) (k v k' : UInt256) :
    slotWord (σ.insert k v) k' = if k' = k then v.toNat else slotWord σ k' := by
  unfold slotWord
  rw [RBTree.RBMap.find?_insert]
  by_cases h : k' = k
  · subst h; simp
  · have : compare k' k ≠ .eq := fun hc => h (UInt256.eq_of_compare hc)
    simp [h, this]

/-- The empty storage reads 0 everywhere. -/
@[simp] theorem slotWord_empty (k : UInt256) : slotWord ∅ k = 0 := rfl

/-- A number below `2^256`, as a word and back. -/
theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 256) : (UInt256.ofNat n).toNat = n := by
  rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- `cond c a b`, as `if`. -/
theorem cond_eq_if (c : Prop) [Decidable c] (a b : Int) : cond c a b = if c then a else b := by
  by_cases h : c <;> simp [cond, h]

/-- `Meets` from a proof of each translated statement. -/
theorem meets_of_translate {i : Interface} {code : Ast.YulContract} {text : String}
    {ts : List (String × Prop)} (h : translate i code text = .ok ts) (hs : ∀ t ∈ ts, t.2) :
    Meets i code text := by
  unfold Meets; rw [h]; exact hs

/-- `Meets` from the checked specification and a proof of each function's statement. -/
theorem meets_of_checkText {i : Interface} {code : Ast.YulContract} {text : String} {c : Checked}
    (h : checkText i text = .ok c) (hs : ∀ f ∈ c.functions, c.statement code f) :
    Meets i code text := by
  unfold Meets translate
  rw [h]
  simp only [Except.map, Checked.theorems, List.mem_map]
  rintro _ ⟨f, hf, rfl⟩
  exact hs f hf

/-- `Establishes` from the checked specification and a proof of its statement about a
deployment. -/
theorem establishes_of_checkText {i : Interface} {params : List Ratsol.Abi.SolType}
    {deploy : AccountAddress → UInt256 → List Nat → Outcome} {text : String} {c : Checked}
    {self : AccountAddress} (h : checkText i text = .ok c)
    (hs : c.initStatement params deploy self) : Establishes i params deploy text self := by
  unfold Establishes
  rw [h]
  exact hs

/-- Not `Meets`, from one translated statement that fails. -/
theorem not_meets_of_translate {i : Interface} {code : Ast.YulContract} {text : String}
    {ts : List (String × Prop)} (h : translate i code text = .ok ts) {t : String × Prop} (ht : t ∈ ts)
    (hf : ¬ t.2) : ¬ Meets i code text := by
  unfold Meets; rw [h]; exact fun hs => hf (hs t ht)

end Ratsol.Spec
