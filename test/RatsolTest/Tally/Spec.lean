import RatsolTest.Tally.Add
import Ratsol.Spec.Lemmas
import Ratsol.Tactic.KernelRfl

/-!
# Tally example: the specification

`Tally.spec` is a snapshot of `spec/Tally.spec` in ratsol-examples. The kernel checks that its
translation is exactly the statements written out below (`tallySpec_translate`), one per function.
Each assumes the specification's invariant, that the counts add up to `total` (`CountsAddUp`),
before the call, and asks for it again after a call that does not revert:

- `addStatement`: `add(x)` reverts exactly when `msg.value ≠ 0` or adding `x < cap ? x : cap` to the
  caller's count or to `total` would pass `2^256 - 1`; otherwise it adds that amount to both, keeps
  `cap`, and changes no other count;
- `countsStatement`, `totalStatement`, `capStatement`: each getter reverts exactly when
  `msg.value ≠ 0`, and otherwise returns its variable and changes nothing.

Each statement assumes `MappingSlotsInjective 3`, collision freedom for Tally's three slots.
`tallyCode` meets the specification by symbolic execution (`tally_meets`, in `VC.lean`). The
specification writes the capped amount as `x < cap ? x : cap`; `capped_eq` turns it into the
`min x cap` of the theorems.

Control: `tallyBuggy_fails` proves that `TallyBuggy`, whose `_min` returns the larger value, does not
meet the same specification: it adds `x` above the cap (`mutantAddExceedsCap`), from the empty
storage, which meets the invariant.
-/

namespace RatsolTest.Tally

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout Ratsol.Spec

/-- The specification, from `spec/Tally.spec` in ratsol-examples. -/
def tallySpec : String := include_str "Tally.spec"

/-- What the specification is checked against: Tally's name, state variables and selectors, which
`lake exe crossCheck` compares with `solc`'s output. -/
def interface : Interface :=
  { contract := "Tally"
    vars := handWritten.vars
    selectors := handWritten.selectors
    unselected := [] }

/-- `counts[a]` in storage `σ`. -/
abbrev countIn (σ : Storage) (a : Nat) : Nat := slotWord σ (mappingSlot (.ofNat 0) (.ofNat a))
/-- `total` in storage `σ`. -/
abbrev totalIn (σ : Storage) : Nat := slotWord σ (.ofNat 1)
/-- `cap` in storage `σ`. -/
abbrev capIn (σ : Storage) : Nat := slotWord σ (.ofNat 2)
/-- `x < cap ? x : cap` in storage `σ`. -/
noncomputable abbrev capped (σ : Storage) (x : Nat) : Int := Ratsol.Spec.cond ((x : Int) < capIn σ) x (capIn σ)
/-- The invariant: the counts add up to `total`, in the integers. -/
abbrev CountsAddUp (σ : Storage) : Prop := (Ratsol.Ghost.mappingSum (slotWord σ) 0 : Int) = totalIn σ

/-- The getters change nothing: `total`, `cap` and every count are as before. -/
abbrev Unchanged (σ σ' : Storage) : Prop :=
  ((totalIn σ' : Int) = totalIn σ ∧ (capIn σ' : Int) = capIn σ) ∧
    ∀ b : Nat, b < 2 ^ 160 → (countIn σ' b : Int) = countIn σ b

/-- What the specification asks of `add(uint256)`. -/
def addStatement (code : YulContract) : Prop :=
  MappingSlotsInjective 3 → ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256) (x : Nat),
    x < 2 ^ 256 → CountsAddUp σ →
    let r := call code σ caller value selAdd [x]
    ((value.toNat : Int) ≠ 0 ∨ (2 ^ 256 - 1 : Int) < countIn σ caller.val + capped σ x ∨
        (2 ^ 256 - 1 : Int) < totalIn σ + capped σ x → callReverted r = true) ∧
    (¬((value.toNat : Int) ≠ 0 ∨ (2 ^ 256 - 1 : Int) < countIn σ caller.val + capped σ x ∨
        (2 ^ 256 - 1 : Int) < totalIn σ + capped σ x) →
      ∃ σ', storageAfter r = some σ' ∧
        (((countIn σ' caller.val : Int) = countIn σ caller.val + capped σ x ∧
          (totalIn σ' : Int) = totalIn σ + capped σ x ∧ (capIn σ' : Int) = capIn σ ∧
          ∀ b : Nat, b < 2 ^ 160 → (b : Int) ≠ caller.val → (countIn σ' b : Int) = countIn σ b) ∧
          CountsAddUp σ'))

/-- What the specification asks of `counts(address)`. -/
def countsStatement (code : YulContract) : Prop :=
  MappingSlotsInjective 3 → ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256) (a : Nat),
    a < 2 ^ 160 → CountsAddUp σ →
    let r := call code σ caller value selCounts [a]
    ((value.toNat : Int) ≠ 0 → callReverted r = true) ∧
    (¬(value.toNat : Int) ≠ 0 →
      ∃ σ', storageAfter r = some σ' ∧
        ∃ res, res < 2 ^ 256 ∧ returnData r = some (UInt256.ofNat res).toByteArray ∧
          (((res : Int) = countIn σ' a ∧ Unchanged σ σ') ∧ CountsAddUp σ'))

/-- What the specification asks of `total()`. -/
def totalStatement (code : YulContract) : Prop :=
  MappingSlotsInjective 3 → ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256),
    CountsAddUp σ →
    let r := call code σ caller value selTotal []
    ((value.toNat : Int) ≠ 0 → callReverted r = true) ∧
    (¬(value.toNat : Int) ≠ 0 →
      ∃ σ', storageAfter r = some σ' ∧
        ∃ res, res < 2 ^ 256 ∧ returnData r = some (UInt256.ofNat res).toByteArray ∧
          (((res : Int) = totalIn σ' ∧ Unchanged σ σ') ∧ CountsAddUp σ'))

/-- What the specification asks of `cap()`. -/
def capStatement (code : YulContract) : Prop :=
  MappingSlotsInjective 3 → ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256),
    CountsAddUp σ →
    let r := call code σ caller value selCap []
    ((value.toNat : Int) ≠ 0 → callReverted r = true) ∧
    (¬(value.toNat : Int) ≠ 0 →
      ∃ σ', storageAfter r = some σ' ∧
        ∃ res, res < 2 ^ 256 ∧ returnData r = some (UInt256.ofNat res).toByteArray ∧
          (((res : Int) = capIn σ' ∧ Unchanged σ σ') ∧ CountsAddUp σ'))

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

/-- The empty storage meets the invariant: every count and the total are 0. -/
private theorem countsAddUp_empty : CountsAddUp ∅ := by
  rw [CountsAddUp, Ratsol.Ghost.mappingSum_eq_zero fun _ _ => rfl]
  rfl

set_option maxRecDepth 100000 in
/-- `TallyBuggy` does not: from an empty storage, where `cap` is 0 and the invariant holds, `add(1)`
should leave the caller's count at 0 but sets it to 1. -/
theorem tallyBuggy_fails (hinj : MappingSlotsInjective 3) : ¬ Meets interface tallyBuggyCode tallySpec := by
  refine not_meets_of_translate (tallySpec_translate tallyBuggyCode)
    (t := ("add(uint256)", addStatement tallyBuggyCode)) (by simp) fun h => ?_
  have hm := mutantAddExceedsCap ∅ 0 1 (by decide) (countSlot_ne_total hinj 0) (by decide) (by decide) (by decide)
  obtain ⟨σ', hσ', hcnt⟩ := (h hinj ∅ 0 ⟨0⟩ 1 (by decide) countsAddUp_empty).2 (by simp [capped_eq])
  have h1 := slotWord_of_slotAfter hσ' hm
  have h2 := hcnt.1.1
  simp only [countIn, capped_eq] at h2
  rw [show mappingSlot (.ofNat 0) (.ofNat (0 : AccountAddress).val) = countSlot 0 from rfl, h1] at h2
  have h0 : (slotOf ∅ (countSlot 0)).toNat = 0 := rfl
  rw [h0, toNat_ofNat_lt (by decide)] at h2
  simp [capIn] at h2

#assert_proved tallyBuggy_fails

end RatsolTest.Tally
