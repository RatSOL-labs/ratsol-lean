import RatsolTest.Range.Include
import Ratsol.Spec.Lemmas
import Ratsol.Tactic.KernelRfl

/-!
# Range example: the specification

`Range.spec` is a snapshot of `spec/Range.spec` in ratsol-examples. Its state variables are packed:
`low` and `high` share slot 0, `keeper` and `frozen` slot 1, and the specification reads each as its
field (`Ratsol.Layout.Field.get`). The kernel checks that its translation is exactly the statements
written out below (`rangeSpec_translate`). Each assumes the specification's invariant, that the range
is not empty (`Ordered`: `low ≤ high`), before the call, and asks for it again after a call that does
not revert:

- `includeStatement`: `include(x)` reverts exactly when `msg.value ≠ 0` or `frozen`; otherwise `low`
  becomes `x < low ? x : low`, `high` becomes `x > high ? x : high`, and `keeper` and `frozen` are
  kept;
- `setFrozenStatement`: `setFrozen(f)` reverts exactly when `msg.value ≠ 0` or the caller is not the
  keeper; otherwise `frozen` becomes `f` and the other fields are kept;
- `getterStatement`: each getter reverts exactly when `msg.value ≠ 0`, and otherwise returns its
  field, one word, and changes no field. `frozen()` returns a bool: true when the stored byte is not
  0.

`rangeCode` meets the specification by symbolic execution (`range_meets`, in `VC.lean`). Range has
no mapping, so no statement assumes anything about keccak256. `include` needs the invariant before
the call: from a storage with `high < x < low`, the contract's assert fails
(`includeBrokenRangePanics`).

Control: `rangeBuggy_fails` proves that `RangeBuggy`, which sets `high` whenever `low ≤ x`, does not
meet the same specification: an `x` inside the range shrinks it (`mutantIncludeInsideShrinks`), from
a storage that meets the invariant.
-/

namespace RatsolTest.Range

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout Ratsol.Spec

/-- The specification, from `spec/Range.spec` in ratsol-examples. -/
def rangeSpec : String := include_str "Range.spec"

/-- What the specification is checked against: Range's name, state variables and selectors, which
`lake exe crossCheck` compares with `solc`'s output. -/
def interface : Interface :=
  { contract := "Range"
    vars := handWritten.vars
    selectors := handWritten.selectors
    unselected := [] }

/-- `low` in storage `σ`. -/
abbrev lowIn (σ : Storage) : Nat := lowField.get (slotWord σ (.ofNat 0))
/-- `high` in storage `σ`. -/
abbrev highIn (σ : Storage) : Nat := highField.get (slotWord σ (.ofNat 0))
/-- `keeper` in storage `σ`. -/
abbrev keeperIn (σ : Storage) : Nat := keeperField.get (slotWord σ (.ofNat 1))
/-- The `frozen` byte in storage `σ`; `frozen` is true when it is not 0. -/
abbrev frozenIn (σ : Storage) : Nat := frozenField.get (slotWord σ (.ofNat 1))

/-- The invariant: the range is not empty, in the integers. -/
abbrev Ordered (σ : Storage) : Prop := (lowIn σ : Int) ≤ highIn σ

/-- Every field is as before. -/
abbrev Unchanged (σ σ' : Storage) : Prop :=
  (((lowIn σ' : Int) = lowIn σ ∧ (highIn σ' : Int) = highIn σ) ∧ (keeperIn σ' : Int) = keeperIn σ) ∧
    ((frozenIn σ' : Int) ≠ 0 ↔ (frozenIn σ : Int) ≠ 0)

/-- What the specification asks of `include(uint128)`. -/
def includeStatement (code : YulContract) : Prop :=
  ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256) (x : Nat), x < 2 ^ 128 →
    Ordered σ →
    let r := call code σ caller value selInclude [x]
    ((value.toNat : Int) ≠ 0 ∨ (frozenIn σ : Int) ≠ 0 → callReverted r = true) ∧
    (¬((value.toNat : Int) ≠ 0 ∨ (frozenIn σ : Int) ≠ 0) →
      ∃ σ', storageAfter r = some σ' ∧
        (((lowIn σ' : Int) = Ratsol.Spec.cond ((x : Int) < lowIn σ) x (lowIn σ) ∧
          (highIn σ' : Int) = Ratsol.Spec.cond ((highIn σ : Int) < x) x (highIn σ) ∧
          (keeperIn σ' : Int) = keeperIn σ ∧ ((frozenIn σ' : Int) ≠ 0 ↔ (frozenIn σ : Int) ≠ 0)) ∧
          Ordered σ'))

/-- What the specification asks of `setFrozen(bool)`. -/
def setFrozenStatement (code : YulContract) : Prop :=
  ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256) (f : Nat), f < 2 → Ordered σ →
    let r := call code σ caller value selSetFrozen [f]
    ((value.toNat : Int) ≠ 0 ∨ (caller.val : Int) ≠ keeperIn σ → callReverted r = true) ∧
    (¬((value.toNat : Int) ≠ 0 ∨ (caller.val : Int) ≠ keeperIn σ) →
      ∃ σ', storageAfter r = some σ' ∧
        ((((frozenIn σ' : Int) ≠ 0 ↔ (f : Int) ≠ 0) ∧
          ((lowIn σ' : Int) = lowIn σ ∧ (highIn σ' : Int) = highIn σ) ∧ (keeperIn σ' : Int) = keeperIn σ) ∧
          Ordered σ'))

/-- What the specification asks of a getter with selector `sel` whose result, below `bound`, is
related to the storage after the call by `ok`. -/
def getterStatement (code : YulContract) (sel bound : Nat) (ok : Nat → Storage → Prop) : Prop :=
  ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256), Ordered σ →
    let r := call code σ caller value sel []
    ((value.toNat : Int) ≠ 0 → callReverted r = true) ∧
    (¬(value.toNat : Int) ≠ 0 →
      ∃ σ', storageAfter r = some σ' ∧
        ∃ res, res < bound ∧ returnData r = some (UInt256.ofNat res).toByteArray ∧
          ((ok res σ' ∧ Unchanged σ σ') ∧ Ordered σ'))

/-- The translation of the specification is exactly the six statements above, for any code. -/
theorem rangeSpec_translate (code : YulContract) :
    translate interface code rangeSpec
      = .ok [("include(uint128)", includeStatement code), ("setFrozen(bool)", setFrozenStatement code),
          ("low()", getterStatement code selLow (2 ^ 128) fun res σ' => (res : Int) = lowIn σ'),
          ("high()", getterStatement code selHigh (2 ^ 128) fun res σ' => (res : Int) = highIn σ'),
          ("keeper()", getterStatement code selKeeper (2 ^ 160) fun res σ' => (res : Int) = keeperIn σ'),
          ("frozen()", getterStatement code selFrozen 2 fun res σ' => ((res : Int) ≠ 0 ↔ (frozenIn σ' : Int) ≠ 0))] := by
  kernel_rfl

/-- A field of a slot after the call, from a theorem about that field. -/
theorem field_after {r : Outcome} {σ' : Storage} (hσ' : storageAfter r = some σ') {k w : UInt256}
    (h : slotAfter k r = some w) {f : Field} {v : Nat} (hv : (slotAfter k r).map (f.get ·.toNat) = some v) :
    f.get (slotWord σ' k) = v := by
  rw [h] at hv
  rw [slotWord_of_slotAfter hσ' h]
  simpa using hv

set_option maxRecDepth 100000 in
/-- `RangeBuggy` does not: with `low = 0` and `high = 2`, which meets the invariant, `include(1)`
should keep `high` at 2 but sets it to 1. -/
theorem rangeBuggy_fails : ¬ Meets interface rangeBuggyCode rangeSpec := by
  refine not_meets_of_translate (rangeSpec_translate rangeBuggyCode)
    (t := ("include(uint128)", includeStatement rangeBuggyCode)) (by simp) fun h => ?_
  obtain ⟨σ, h0, h1⟩ : ∃ σ : Storage, word σ 0 = 2 ^ 129 ∧ word σ 1 = 0 :=
    ⟨(∅ : Storage).insert (.ofNat 0) (.ofNat (2 ^ 129)), by
      simp [word, RBTree.RBMap.find?_insert], by simp [word, RBTree.RBMap.find?_insert]; rfl⟩
  have hlow : lowField.get (word σ 0) = 0 := by rw [h0]; decide
  have hhigh : highField.get (word σ 0) = 2 := by rw [h0]; decide
  have hfz : frozenField.get (word σ 1) = 0 := by rw [h1]; decide
  obtain ⟨hm, -⟩ := mutantIncludeInsideShrinks σ 0 1 (by decide) hfz (by omega) (by omega)
  obtain ⟨w, hw, -⟩ := Option.map_eq_some_iff.1 hm
  obtain ⟨σ', hσ', ⟨-, hhi, -⟩, -⟩ := (h σ 0 ⟨0⟩ 1 (by decide) (by
    show ((lowField.get (word σ 0) : Nat) : Int) ≤ ((highField.get (word σ 0) : Nat) : Int)
    omega)).2 (by
      rintro (h | h)
      · exact h rfl
      · exact h (by show ((frozenField.get (word σ 1) : Nat) : Int) = 0; rw [hfz]; rfl))
  have := field_after hσ' hw hm
  change ((highField.get (slotWord σ' (.ofNat 0)) : Nat) : Int) = Ratsol.Spec.cond (((highField.get (word σ 0) : Nat) : Int) < ((1 : Nat) : Int)) _ _ at hhi
  rw [this, hhigh, cond_neg (by decide), show highIn σ = 2 from hhigh] at hhi
  exact absurd hhi (by decide)

#assert_proved rangeBuggy_fails

end RatsolTest.Range
