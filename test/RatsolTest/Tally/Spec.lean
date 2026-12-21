import RatsolTest.Tally.Getters
import RatsolTest.Tally.Add
import Ratsol.Spec.Lemmas
import Ratsol.Tactic.KernelRfl

/-!
# Tally example: the specification

`Tally.spec` is a snapshot of `spec/Tally.spec` in ratsol-examples. The kernel checks that its
translation is exactly the statements written out below (`tallySpec_translate`), one per function:

- `addStatement`: `add(x)` reverts exactly when `msg.value ≠ 0` or adding `x < cap ? x : cap` to the
  caller's count or to `total` would pass `2^256 - 1`; otherwise it adds that amount to both, keeps
  `cap`, and changes no other count;
- `countsStatement`, `totalStatement`, `capStatement`: each getter reverts exactly when
  `msg.value ≠ 0`, and otherwise returns its variable and changes nothing.

Each statement assumes `MappingSlotsInjective 3`, collision freedom for Tally's three slots. They are
proved from the theorems of `Add.lean` and `Getters.lean`, so `tallyCode` meets the specification
(`tally_meets`). The specification writes the capped amount as `x < cap ? x : cap`; `capped_eq` turns
it into the `min x cap` of the theorems.

Control: `tallyBuggy_fails` proves that `TallyBuggy`, whose `_min` returns the larger value, does not
meet the same specification: it adds `x` above the cap (`mutantAddExceedsCap`).
-/

namespace RatsolTest.Tally

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout Ratsol.Spec

/-- The specification, from `spec/Tally.spec` in ratsol-examples. -/
def tallySpec : String := include_str "Tally.spec"

/-- What the specification is checked against: Tally's name, state variables and selectors, which
`lake exe crossCheck` compares with `solc`'s output. -/
def interface : Interface := ⟨"Tally", handWritten.vars, handWritten.selectors⟩

/-- `counts[a]` in storage `σ`. -/
abbrev countIn (σ : Storage) (a : Nat) : Nat := slotWord σ (mappingSlot (.ofNat 0) (.ofNat a))
/-- `total` in storage `σ`. -/
abbrev totalIn (σ : Storage) : Nat := slotWord σ (.ofNat 1)
/-- `cap` in storage `σ`. -/
abbrev capIn (σ : Storage) : Nat := slotWord σ (.ofNat 2)
/-- `x < cap ? x : cap` in storage `σ`. -/
noncomputable abbrev capped (σ : Storage) (x : Nat) : Int := Ratsol.Spec.cond ((x : Int) < capIn σ) x (capIn σ)

/-- The getters change nothing: `total`, `cap` and every count are as before. -/
abbrev Unchanged (σ σ' : Storage) : Prop :=
  ((totalIn σ' : Int) = totalIn σ ∧ (capIn σ' : Int) = capIn σ) ∧
    ∀ b : Nat, b < 2 ^ 160 → (countIn σ' b : Int) = countIn σ b

/-- What the specification asks of `add(uint256)`. -/
def addStatement (code : YulContract) : Prop :=
  MappingSlotsInjective 3 → ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256) (x : Nat),
    x < 2 ^ 256 →
    let r := call code σ caller value selAdd [x]
    ((value.toNat : Int) ≠ 0 ∨ (2 ^ 256 - 1 : Int) < countIn σ caller.val + capped σ x ∨
        (2 ^ 256 - 1 : Int) < totalIn σ + capped σ x → callReverted r = true) ∧
    (¬((value.toNat : Int) ≠ 0 ∨ (2 ^ 256 - 1 : Int) < countIn σ caller.val + capped σ x ∨
        (2 ^ 256 - 1 : Int) < totalIn σ + capped σ x) →
      ∃ σ', storageAfter r = some σ' ∧
        (countIn σ' caller.val : Int) = countIn σ caller.val + capped σ x ∧
        (totalIn σ' : Int) = totalIn σ + capped σ x ∧ (capIn σ' : Int) = capIn σ ∧
        ∀ b : Nat, b < 2 ^ 160 → (b : Int) ≠ caller.val → (countIn σ' b : Int) = countIn σ b)

/-- What the specification asks of `counts(address)`. -/
def countsStatement (code : YulContract) : Prop :=
  MappingSlotsInjective 3 → ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256) (a : Nat),
    a < 2 ^ 160 →
    let r := call code σ caller value selCounts [a]
    ((value.toNat : Int) ≠ 0 → callReverted r = true) ∧
    (¬(value.toNat : Int) ≠ 0 →
      ∃ σ', storageAfter r = some σ' ∧
        ∃ res, res < 2 ^ 256 ∧ returnData r = some (UInt256.ofNat res).toByteArray ∧
          (res : Int) = countIn σ' a ∧ Unchanged σ σ')

/-- What the specification asks of `total()`. -/
def totalStatement (code : YulContract) : Prop :=
  MappingSlotsInjective 3 → ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256),
    let r := call code σ caller value selTotal []
    ((value.toNat : Int) ≠ 0 → callReverted r = true) ∧
    (¬(value.toNat : Int) ≠ 0 →
      ∃ σ', storageAfter r = some σ' ∧
        ∃ res, res < 2 ^ 256 ∧ returnData r = some (UInt256.ofNat res).toByteArray ∧
          (res : Int) = totalIn σ' ∧ Unchanged σ σ')

/-- What the specification asks of `cap()`. -/
def capStatement (code : YulContract) : Prop :=
  MappingSlotsInjective 3 → ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256),
    let r := call code σ caller value selCap []
    ((value.toNat : Int) ≠ 0 → callReverted r = true) ∧
    (¬(value.toNat : Int) ≠ 0 →
      ∃ σ', storageAfter r = some σ' ∧
        ∃ res, res < 2 ^ 256 ∧ returnData r = some (UInt256.ofNat res).toByteArray ∧
          (res : Int) = capIn σ' ∧ Unchanged σ σ')

/-- The translation of the specification is exactly the four statements above, for any code. -/
theorem tallySpec_translate (code : YulContract) :
    translate interface code tallySpec
      = .ok [("add(uint256)", addStatement code), ("counts(address)", countsStatement code),
          ("total()", totalStatement code), ("cap()", capStatement code)] := by
  kernel_rfl

/-- `x < cap ? x : cap` is `min x cap`, the form the theorems use. -/
theorem capped_eq (σ : Storage) (x : Nat) : capped σ x = ((min x (capIn σ) : Nat) : Int) := by
  simp only [capped, Ratsol.Spec.cond_eq_if]
  split <;> omega

/-- `add`, from `addValueReverts`, the two overflow theorems, `addCredits`, `addKeepsOtherSlots` and
`addKeepsOtherCounts`. -/
theorem add_meets : addStatement tallyCode := by
  intro hinj σ caller value x hx
  have hne1 := countSlot_ne_total hinj caller
  have hne2 : countSlot caller ≠ .ofNat 2 := hinj.ne_static (by decide) (by decide) caller
  simp only [capped_eq]
  have hcount : (slotOf σ (countSlot caller)).toNat = countIn σ caller.val := rfl
  have htotal : (slotOf σ (.ofNat 1)).toNat = totalIn σ := rfl
  have hcapv : (slotOf σ (.ofNat 2)).toNat = capIn σ := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hv : value = ⟨0⟩
    · subst hv
      by_cases hc : 2 ^ 256 ≤ (slotOf σ (countSlot caller)).toNat + min x (slotOf σ (.ofNat 2)).toNat
      · exact callReverted_of_revertData (addCountOverflowReverts σ caller x hx hc)
      · refine callReverted_of_revertData (addTotalOverflowReverts σ caller x hx hne1 (by omega) ?_)
        rw [hcount, hcapv] at hc; rw [htotal, hcapv]
        rcases h with h | h | h
        · exact absurd rfl h
        · omega
        · omega
    · exact addValueReverts σ caller value x hv
  · simp only [not_or, not_lt] at h
    obtain ⟨hv, hc, ht⟩ := h
    have hv' := value_eq_zero hv
    subst hv'
    have hc' : (slotOf σ (countSlot caller)).toNat + min x (slotOf σ (.ofNat 2)).toNat < 2 ^ 256 := by
      rw [hcount, hcapv]; omega
    have ht' : (slotOf σ (.ofNat 1)).toNat + min x (slotOf σ (.ofNat 2)).toNat < 2 ^ 256 := by
      rw [htotal, hcapv]; omega
    obtain ⟨h1, h2⟩ := addCredits σ caller x hx hne1 hc' ht'
    obtain ⟨σ', hσ', -⟩ := storageAfter_of_slotAfter h1
    refine ⟨σ', hσ', ?_, ?_, ?_, fun b hb hb' => ?_⟩
    · show (slotWord σ' (countSlot caller) : Int) = _
      rw [slotWord_of_slotAfter hσ' h1, toNat_ofNat_lt hc', hcount, hcapv]; push_cast; rfl
    · show (slotWord σ' (.ofNat 1) : Int) = _
      rw [slotWord_of_slotAfter hσ' h2, toNat_ofNat_lt ht', htotal, hcapv]; push_cast; rfl
    · show (slotWord σ' (.ofNat 2) : Int) = _
      rw [slotWord_of_slotAfter hσ' (addKeepsOtherSlots σ caller x hx hne1 hc' ht' _ hne2.symm (by decide))]
      rfl
    · exact entry_kept hσ' 0 (· ≠ caller) (fun o ho => addKeepsOtherCounts hinj σ caller o x hx hc' ht' ho) b hb
        (addrOf_ne hb hb')

/-- The getters, from the theorems of `Getters.lean`. -/
theorem counts_meets : countsStatement tallyCode := by
  intro _ σ caller value a ha
  refine ⟨fun hv => dispatcherCountsGetterValueReverts σ caller value a (value_ne_zero hv), fun hv => ?_⟩
  have hv' := value_eq_zero hv
  subst hv'
  exact ⟨σ, dispatcherCountsGetterKeeps σ caller a ha, _, slotWord_lt _ _,
    returnData_slotWord (dispatcherCountsGetter σ caller a ha), rfl, ⟨rfl, rfl⟩, fun _ _ => rfl⟩

theorem total_meets : totalStatement tallyCode := by
  intro _ σ caller value
  refine ⟨fun hv => dispatcherTotalGetterValueReverts σ caller value (value_ne_zero hv), fun hv => ?_⟩
  have hv' := value_eq_zero hv
  subst hv'
  exact ⟨σ, dispatcherTotalGetterKeeps σ caller, _, slotWord_lt _ _,
    returnData_slotWord (dispatcherTotalGetter σ caller), rfl, ⟨rfl, rfl⟩, fun _ _ => rfl⟩

theorem cap_meets : capStatement tallyCode := by
  intro _ σ caller value
  refine ⟨fun hv => dispatcherCapGetterValueReverts σ caller value (value_ne_zero hv), fun hv => ?_⟩
  have hv' := value_eq_zero hv
  subst hv'
  exact ⟨σ, dispatcherCapGetterKeeps σ caller, _, slotWord_lt _ _,
    returnData_slotWord (dispatcherCapGetter σ caller), rfl, ⟨rfl, rfl⟩, fun _ _ => rfl⟩

set_option maxRecDepth 100000 in
/-- `tallyCode` meets `Tally.spec`, given collision freedom for its slots. -/
theorem tally_meets : Meets interface tallyCode tallySpec :=
  meets_of_translate (tallySpec_translate tallyCode) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨add_meets, counts_meets, total_meets, cap_meets⟩)

#assert_proved tally_meets

set_option maxRecDepth 100000 in
/-- `TallyBuggy` does not: from an empty storage, where `cap` is 0, `add(1)` should leave the caller's
count at 0 but sets it to 1. -/
theorem tallyBuggy_fails (hinj : MappingSlotsInjective 3) : ¬ Meets interface tallyBuggyCode tallySpec := by
  refine not_meets_of_translate (tallySpec_translate tallyBuggyCode)
    (t := ("add(uint256)", addStatement tallyBuggyCode)) (by simp) fun h => ?_
  have hm := mutantAddExceedsCap ∅ 0 1 (by decide) (countSlot_ne_total hinj 0) (by decide) (by decide) (by decide)
  obtain ⟨σ', hσ', hcnt⟩ := (h hinj ∅ 0 ⟨0⟩ 1 (by decide)).2 (by simp [capped_eq])
  have h1 := slotWord_of_slotAfter hσ' hm
  have h2 := hcnt.1
  simp only [countIn, capped_eq] at h2
  rw [show mappingSlot (.ofNat 0) (.ofNat (0 : AccountAddress).val) = countSlot 0 from rfl, h1] at h2
  have h0 : (slotOf ∅ (countSlot 0)).toNat = 0 := rfl
  rw [h0, toNat_ofNat_lt (by decide)] at h2
  simp [capIn] at h2

#assert_proved tallyBuggy_fails

end RatsolTest.Tally
