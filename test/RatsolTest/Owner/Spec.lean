import RatsolTest.Owner.Dispatcher
import Ratsol.Spec.Lemmas
import Ratsol.Tactic.KernelRfl

/-!
# Owner example: the specification

`Owner.spec` is a snapshot of `spec/Owner.spec` in ratsol-examples (`scripts/check_specs.py` compares
them). `Ratsol.Spec.translate` turns it into one statement per function, and the kernel checks that
these are exactly the statements written out below (`ownerSpec_translate`, `kernel_rfl`):

- `setOwnerStatement`: for any storage, caller, `msg.value` and clean address argument, the call
  reverts exactly when `msg.value ≠ 0` or the caller is not the stored owner, and otherwise ends
  normally with the owner set to the argument;
- `ownerGetterStatement`: `owner()` reverts exactly when `msg.value ≠ 0`, and otherwise returns the
  stored owner, one word, and leaves the owner as it was.

Both are proved from the theorems of `Dispatcher.lean`, with no symbolic execution in this file
(`setOwner_meets`, `ownerGetter_meets`), so `ownerCode` meets the specification (`owner_meets`). The
owner in the specification is the low 20 bytes of slot 0, the field the layout rule gives `owner`;
`storedOwner_val` shows it is the address the theorems call `storedOwner`.

Control: `ownerBuggy_fails` proves that `OwnerBuggy` does not meet the same specification. With the
access check removed, a call from an address other than the owner succeeds instead of reverting
(`mutantDispatcherAnyoneSets`).
-/

namespace RatsolTest.Owner

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout Ratsol.Spec

/-- The specification, from `spec/Owner.spec` in ratsol-examples. -/
def ownerSpec : String := include_str "Owner.spec"

/-- What the specification is checked against: Owner's name, state variables and selectors, which
`lake exe crossCheck` compares with `solc`'s output. -/
def interface : Interface := ⟨"Owner", handWritten.vars, handWritten.selectors⟩

/-- `owner`: the low 20 bytes of slot 0. -/
def ownerField : Field := ⟨0, 0, 20⟩

/-- The owner in storage `σ`, as the specification reads it. -/
abbrev ownerIn (σ : Storage) : Nat := ownerField.get (slotWord σ (.ofNat 0))

/-- What the specification asks of `setOwner(address)`. -/
def setOwnerStatement (code : YulContract) : Prop :=
  ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256) (newOwner : Nat), newOwner < 2 ^ 160 →
    let r := call code σ caller value selSetOwner [newOwner]
    ((value.toNat : Int) ≠ 0 ∨ (caller.val : Int) ≠ ownerIn σ → callReverted r = true) ∧
    (¬((value.toNat : Int) ≠ 0 ∨ (caller.val : Int) ≠ ownerIn σ) →
      ∃ σ', storageAfter r = some σ' ∧ (ownerIn σ' : Int) = newOwner)

/-- What the specification asks of `owner()`. -/
def ownerGetterStatement (code : YulContract) : Prop :=
  ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256),
    let r := call code σ caller value selOwner []
    ((value.toNat : Int) ≠ 0 → callReverted r = true) ∧
    (¬(value.toNat : Int) ≠ 0 →
      ∃ σ', storageAfter r = some σ' ∧
        ∃ res, res < 2 ^ 160 ∧ returnData r = some (UInt256.ofNat res).toByteArray ∧
          (res : Int) = ownerIn σ' ∧ (ownerIn σ' : Int) = ownerIn σ)

/-- The translation of the specification is exactly the two statements above, for any code. -/
theorem ownerSpec_translate (code : YulContract) :
    translate interface code ownerSpec
      = .ok [("setOwner(address)", setOwnerStatement code), ("owner()", ownerGetterStatement code)] := by
  kernel_rfl

/-- The owner as the specification reads it is the owner as the theorems read it. -/
theorem storedOwner_val (σ : Storage) : (storedOwner σ).val = ownerIn σ := by
  simp only [storedOwner, AccountAddress.ofUInt256, ownerIn, ownerField, Field.get, bits, slotWord]
  generalize (σ.find? (UInt256.ofNat 0)).getD (UInt256.ofNat 0) = w
  have hA : AccountAddress.size = 2 ^ 160 := by decide
  have hm : (addrMask.val.val) = 2 ^ 160 - 1 := by decide
  rw [Fin.val_ofNat, hA, Nat.mod_mod, land_val, hm, Nat.and_two_pow_sub_one_eq_mod]
  simp [UInt256.toNat]

/-- `ownerAfter` is `storedOwner` of the storage after the call. -/
theorem ownerAfter_eq (r : Outcome) : ownerAfter r = (storageAfter r).map storedOwner := by
  rcases r with e | ⟨s, _⟩
  · cases e <;> simp [ownerAfter, storageAfter, Option.map_map, Function.comp_def]
  · simp [ownerAfter, storageAfter, Option.map_map, Function.comp_def]

/-- `setOwner`, from `dispatcherValueReverts`, `dispatcherNonOwnerReverts` and `dispatcherOwnerSets`. -/
theorem setOwner_meets : setOwnerStatement ownerCode := by
  intro σ caller value n hn
  refine ⟨?_, ?_⟩
  · rintro (hv | hc)
    · refine dispatcherValueReverts σ caller value n fun h => hv ?_
      rw [h]; rfl
    · refine dispatcherNonOwnerReverts σ caller value n (by omega) fun h => hc ?_
      rw [h, storedOwner_val]
  · intro h
    simp only [not_or, not_not] at h
    obtain ⟨hv, hc⟩ := h
    have hv' : value = ⟨0⟩ := (toNat_eq_zero_iff value).1 (by omega)
    have hc' : caller = storedOwner σ := addr_eq_of_val (by rw [storedOwner_val]; omega)
    subst hv' hc'
    have h := dispatcherOwnerSets σ n hn
    rw [ownerAfter_eq] at h
    obtain ⟨σ', hσ', hown⟩ := Option.map_eq_some_iff.1 h
    refine ⟨σ', hσ', ?_⟩
    have := congrArg Fin.val hown
    rw [storedOwner_val] at this
    rw [this, ofUInt256_ofNat_val hn]

/-- `owner()`, from `dispatcherGetterValueReverts`, `dispatcherOwnerGetterKeeps` and
`dispatcherOwnerGetter`. -/
theorem ownerGetter_meets : ownerGetterStatement ownerCode := by
  intro σ caller value
  refine ⟨fun hv => dispatcherGetterValueReverts σ caller value fun h => hv (by rw [h]; rfl), ?_⟩
  intro hv
  have hv' : value = ⟨0⟩ := (toNat_eq_zero_iff value).1 (by omega)
  subst hv'
  refine ⟨σ, dispatcherOwnerGetterKeeps σ caller, (storedOwner σ).val, ?_, dispatcherOwnerGetter σ caller, ?_, rfl⟩
  · have := (storedOwner σ).isLt; simpa [AccountAddress.size] using this
  · rw [storedOwner_val]

set_option maxRecDepth 100000 in
/-- `ownerCode` meets `Owner.spec`. -/
theorem owner_meets : Meets interface ownerCode ownerSpec :=
  meets_of_translate (ownerSpec_translate ownerCode) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨setOwner_meets, ownerGetter_meets⟩)

#assert_proved owner_meets

set_option maxRecDepth 100000 in
/-- `OwnerBuggy` does not: from an empty storage, a call to `setOwner` from address 1 should revert
but succeeds. -/
theorem ownerBuggy_fails : ¬ Meets interface ownerBuggyCode ownerSpec := by
  refine not_meets_of_translate (ownerSpec_translate ownerBuggyCode)
    (t := ("setOwner(address)", setOwnerStatement ownerBuggyCode)) (by simp) ?_
  intro h
  have hrev := (h ∅ 1 ⟨0⟩ 0 (by decide)).1 (Or.inr (by simp [ownerIn, ownerField, Field.get, bits]; decide))
  have hm := mutantDispatcherAnyoneSets ∅ 1 0 (by decide)
  rw [ownerAfter_eq] at hm
  obtain ⟨σ', hσ', _⟩ := Option.map_eq_some_iff.1 hm
  have := callReverted_of_storageAfter hσ'
  simp only [Ratsol.Spec.call] at hrev
  rw [hrev] at this
  exact Bool.noConfusion this

#assert_proved ownerBuggy_fails

end RatsolTest.Owner
