import RatsolTest.Range.Getters
import RatsolTest.Range.Include
import RatsolTest.Range.SetFrozen
import Ratsol.Spec.Lemmas
import Ratsol.Tactic.KernelRfl

/-!
# Range example: the specification

`Range.spec` is a snapshot of `spec/Range.spec` in ratsol-examples. Its state variables are packed:
`low` and `high` share slot 0, `keeper` and `frozen` slot 1, and the specification reads each as its
field (`Ratsol.Layout.Field.get`). The kernel checks that its translation is exactly the statements
written out below (`rangeSpec_translate`):

- `includeStatement`: for a storage with `low ≤ high` (the specification's `requires`), `include(x)`
  reverts exactly when `msg.value ≠ 0` or `frozen`; otherwise `low` becomes `x < low ? x : low`,
  `high` becomes `x > high ? x : high`, and `keeper` and `frozen` are kept;
- `setFrozenStatement`: `setFrozen(f)` reverts exactly when `msg.value ≠ 0` or the caller is not the
  keeper; otherwise `frozen` becomes `f` and the other fields are kept;
- `getterStatement`: each getter reverts exactly when `msg.value ≠ 0`, and otherwise returns its
  field, one word, and changes no field. `frozen()` returns a bool: true when the stored byte is not
  0.

They are proved from the theorems of `Include.lean`, `SetFrozen.lean` and `Getters.lean`, so
`rangeCode` meets the specification (`range_meets`). Range has no mapping, so no statement assumes
anything about keccak256. The `requires` of `include` is needed: from a storage with `high < x < low`,
the contract's assert fails (`includeBrokenRangePanics`).

Control: `rangeBuggy_fails` proves that `RangeBuggy`, which sets `high` whenever `low ≤ x`, does not
meet the same specification: an `x` inside the range shrinks it (`mutantIncludeInsideShrinks`).
-/

namespace RatsolTest.Range

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout Ratsol.Spec

/-- The specification, from `spec/Range.spec` in ratsol-examples. -/
def rangeSpec : String := include_str "Range.spec"

/-- What the specification is checked against: Range's name, state variables and selectors, which
`lake exe crossCheck` compares with `solc`'s output. -/
def interface : Interface := ⟨"Range", handWritten.vars, handWritten.selectors⟩

/-- `low` in storage `σ`. -/
abbrev lowIn (σ : Storage) : Nat := lowField.get (slotWord σ (.ofNat 0))
/-- `high` in storage `σ`. -/
abbrev highIn (σ : Storage) : Nat := highField.get (slotWord σ (.ofNat 0))
/-- `keeper` in storage `σ`. -/
abbrev keeperIn (σ : Storage) : Nat := keeperField.get (slotWord σ (.ofNat 1))
/-- The `frozen` byte in storage `σ`; `frozen` is true when it is not 0. -/
abbrev frozenIn (σ : Storage) : Nat := frozenField.get (slotWord σ (.ofNat 1))

/-- Every field is as before. -/
abbrev Unchanged (σ σ' : Storage) : Prop :=
  (((lowIn σ' : Int) = lowIn σ ∧ (highIn σ' : Int) = highIn σ) ∧ (keeperIn σ' : Int) = keeperIn σ) ∧
    ((frozenIn σ' : Int) ≠ 0 ↔ (frozenIn σ : Int) ≠ 0)

/-- What the specification asks of `include(uint128)`. -/
def includeStatement (code : YulContract) : Prop :=
  ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256) (x : Nat), x < 2 ^ 128 →
    (lowIn σ : Int) ≤ highIn σ →
    let r := call code σ caller value selInclude [x]
    ((value.toNat : Int) ≠ 0 ∨ (frozenIn σ : Int) ≠ 0 → callReverted r = true) ∧
    (¬((value.toNat : Int) ≠ 0 ∨ (frozenIn σ : Int) ≠ 0) →
      ∃ σ', storageAfter r = some σ' ∧
        (lowIn σ' : Int) = Ratsol.Spec.cond ((x : Int) < lowIn σ) x (lowIn σ) ∧
        (highIn σ' : Int) = Ratsol.Spec.cond ((highIn σ : Int) < x) x (highIn σ) ∧
        (keeperIn σ' : Int) = keeperIn σ ∧ ((frozenIn σ' : Int) ≠ 0 ↔ (frozenIn σ : Int) ≠ 0))

/-- What the specification asks of `setFrozen(bool)`. -/
def setFrozenStatement (code : YulContract) : Prop :=
  ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256) (f : Nat), f < 2 →
    let r := call code σ caller value selSetFrozen [f]
    ((value.toNat : Int) ≠ 0 ∨ (caller.val : Int) ≠ keeperIn σ → callReverted r = true) ∧
    (¬((value.toNat : Int) ≠ 0 ∨ (caller.val : Int) ≠ keeperIn σ) →
      ∃ σ', storageAfter r = some σ' ∧
        ((frozenIn σ' : Int) ≠ 0 ↔ (f : Int) ≠ 0) ∧
        ((lowIn σ' : Int) = lowIn σ ∧ (highIn σ' : Int) = highIn σ) ∧ (keeperIn σ' : Int) = keeperIn σ)

/-- What the specification asks of a getter with selector `sel` whose result, below `bound`, is
related to the storage after the call by `ok`. -/
def getterStatement (code : YulContract) (sel bound : Nat) (ok : Nat → Storage → Prop) : Prop :=
  ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256),
    let r := call code σ caller value sel []
    ((value.toNat : Int) ≠ 0 → callReverted r = true) ∧
    (¬(value.toNat : Int) ≠ 0 →
      ∃ σ', storageAfter r = some σ' ∧
        ∃ res, res < bound ∧ returnData r = some (UInt256.ofNat res).toByteArray ∧
          ok res σ' ∧ Unchanged σ σ')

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

/-- `include`, by the position of `x`: below the range (`includeBelow`), above it (`includeAbove`) or
inside it (`includeInside`), each with what it keeps; the reverting cases from `includeValueReverts`
and `includeFrozenReverts`. -/
theorem include_meets : includeStatement rangeCode := by
  intro σ caller value x hx hinv
  have hinv' : lowField.get (word σ 0) ≤ highField.get (word σ 0) := by exact_mod_cast hinv
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hv : value = ⟨0⟩
    · subst hv
      rcases h with h | hf
      · exact absurd rfl h
      · exact callReverted_of_revertData (includeFrozenReverts σ caller x hx fun h0 => hf (by
          show ((frozenField.get (word σ 1) : Nat) : Int) = 0
          rw [h0]; rfl))
    · exact includeValueReverts σ caller value x hv
  · simp only [not_or, not_not] at h
    obtain ⟨hv, hf⟩ := h
    have hv' := value_eq_zero (not_not.2 hv)
    subst hv'
    have hnf : frozenField.get (word σ 1) = 0 := by exact_mod_cast (hf : ((frozenField.get (word σ 1) : Nat) : Int) = 0)
    rcases Nat.lt_or_ge x (lowField.get (word σ 0)) with hlt | hge
    · have h0 := includeBelow σ caller x hx hnf hlt hinv'
      obtain ⟨σ', hσ', -⟩ := storageAfter_of_slotAfter h0
      have h1 := slotWord_kept hσ' (includeBelowKeepsOtherSlots σ caller x hx hnf hlt hinv' (.ofNat 1) (by decide))
      obtain ⟨hlo, hhi⟩ := includeBelowFields σ caller x hx hnf hlt hinv'
      refine ⟨σ', hσ', ?_, ?_, by simp only [keeperIn, h1], by simp only [frozenIn, h1]⟩
      · rw [cond_pos (by exact_mod_cast hlt)]
        show ((lowField.get (slotWord σ' (.ofNat 0)) : Nat) : Int) = x
        rw [field_after hσ' h0 hlo]
      · rw [cond_neg (by show ¬ ((highField.get (word σ 0) : Nat) : Int) < x; omega)]
        show ((highField.get (slotWord σ' (.ofNat 0)) : Nat) : Int) = highField.get (word σ 0)
        rw [field_after hσ' h0 hhi]
    · rcases Nat.lt_or_ge (highField.get (word σ 0)) x with hgt | hle
      · have h0 := includeAbove σ caller x hx hnf hgt hinv'
        obtain ⟨σ', hσ', -⟩ := storageAfter_of_slotAfter h0
        have h1 := slotWord_kept hσ' (includeAboveKeepsOtherSlots σ caller x hx hnf hgt hinv' (.ofNat 1) (by decide))
        obtain ⟨hlo, hhi⟩ := includeAboveFields σ caller x hx hnf hgt hinv'
        refine ⟨σ', hσ', ?_, ?_, by simp only [keeperIn, h1], by simp only [frozenIn, h1]⟩
        · rw [cond_neg (by show ¬ (x : Int) < ((lowField.get (word σ 0) : Nat) : Int); omega)]
          show ((lowField.get (slotWord σ' (.ofNat 0)) : Nat) : Int) = lowField.get (word σ 0)
          rw [field_after hσ' h0 hlo]
        · rw [cond_pos (by exact_mod_cast hgt)]
          show ((highField.get (slotWord σ' (.ofNat 0)) : Nat) : Int) = x
          rw [field_after hσ' h0 hhi]
      · refine ⟨σ, includeInside σ caller x hx hnf hge hle, ?_, ?_, rfl, Iff.rfl⟩
        · rw [cond_neg (by show ¬ (x : Int) < ((lowField.get (word σ 0) : Nat) : Int); omega)]
        · rw [cond_neg (by show ¬ ((highField.get (word σ 0) : Nat) : Int) < x; omega)]

/-- `setFrozen`, from the theorems of `SetFrozen.lean`. -/
theorem setFrozen_meets : setFrozenStatement rangeCode := by
  intro σ caller value f hf
  obtain ⟨b, rfl⟩ : ∃ b : Bool, b.toNat = f := by
    rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hv : value = ⟨0⟩
    · subst hv
      rcases h with h | hk
      · exact absurd rfl h
      · exact callReverted_of_revertData (setFrozenNotKeeperReverts σ caller b fun h => hk (congrArg (fun n : Nat => (n : Int)) h))
    · exact setFrozenValueReverts σ caller value b.toNat hv
  · simp only [not_or, not_not] at h
    obtain ⟨hv, hk⟩ := h
    have hv' := value_eq_zero (not_not.2 hv)
    subst hv'
    have hk' : caller.val = keeperField.get (word σ 1) := by
      exact_mod_cast (hk : ((caller.val : Nat) : Int) = ((keeperField.get (word σ 1) : Nat) : Int))
    have h0 := setFrozenByKeeper σ caller b hk'
    obtain ⟨σ', hσ', -⟩ := storageAfter_of_slotAfter h0
    have h1 := slotWord_kept hσ' (setFrozenKeepsOtherSlots σ caller b hk' (.ofNat 0) (by decide))
    obtain ⟨hfr, hkp⟩ := setFrozenFields σ caller b hk'
    refine ⟨σ', hσ', ?_, ⟨by simp only [lowIn, h1], by simp only [highIn, h1]⟩, ?_⟩
    · show ((frozenField.get (slotWord σ' (.ofNat 1)) : Nat) : Int) ≠ 0 ↔ _
      rw [field_after hσ' h0 hfr]
    · show ((keeperField.get (slotWord σ' (.ofNat 1)) : Nat) : Int) = keeperField.get (word σ 1)
      rw [field_after hσ' h0 hkp]

/-- A getter that changes nothing, is not payable, and returns a result with `ok`. -/
theorem getter_meets {sel bound : Nat} {ok : Nat → Storage → Prop}
    (keeps : ∀ σ caller, storageAfter (call rangeCode σ caller ⟨0⟩ sel []) = some σ)
    (reverts : ∀ σ caller value, value ≠ UInt256.ofNat 0 → callReverted (call rangeCode σ caller value sel []) = true)
    (ret : ∀ σ caller, ∃ res, res < bound ∧
      returnData (call rangeCode σ caller ⟨0⟩ sel []) = some (UInt256.ofNat res).toByteArray ∧ ok res σ) :
    getterStatement rangeCode sel bound ok := by
  intro σ caller value
  refine ⟨fun hv => reverts σ caller value (value_ne_zero hv), fun hv => ?_⟩
  have hv' := value_eq_zero hv
  subst hv'
  obtain ⟨res, hres, hr, hok⟩ := ret σ caller
  exact ⟨σ, keeps σ caller, res, hres, hr, hok, ⟨⟨rfl, rfl⟩, rfl⟩, Iff.rfl⟩

set_option maxRecDepth 100000 in
/-- `rangeCode` meets `Range.spec`. -/
theorem range_meets : Meets interface rangeCode rangeSpec :=
  meets_of_translate (rangeSpec_translate rangeCode) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨include_meets, setFrozen_meets,
      getter_meets dispatcherLowGetterKeeps dispatcherLowGetterValueReverts fun σ caller =>
        ⟨_, bits_lt _ _ _, dispatcherLowGetter σ caller, rfl⟩,
      getter_meets dispatcherHighGetterKeeps dispatcherHighGetterValueReverts fun σ caller =>
        ⟨_, bits_lt _ _ _, dispatcherHighGetter σ caller, rfl⟩,
      getter_meets dispatcherKeeperGetterKeeps dispatcherKeeperGetterValueReverts fun σ caller =>
        ⟨_, bits_lt _ _ _, dispatcherKeeperGetter σ caller, rfl⟩,
      getter_meets dispatcherFrozenGetterKeeps dispatcherFrozenGetterValueReverts fun σ caller =>
        ⟨if frozenField.get (word σ 1) = 0 then 0 else 1, by split <;> decide, ?_, ?_⟩⟩
    · exact (dispatcherFrozenGetter σ caller).trans (by split <;> rfl)
    · show _ ↔ ((frozenField.get (word σ 1) : Nat) : Int) ≠ 0
      split <;> simp_all)

#assert_proved range_meets

set_option maxRecDepth 100000 in
/-- `RangeBuggy` does not: with `low = 0` and `high = 2`, `include(1)` should keep `high` at 2 but sets
it to 1. -/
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
  obtain ⟨σ', hσ', -, hhi, -⟩ := (h σ 0 ⟨0⟩ 1 (by decide) (by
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
