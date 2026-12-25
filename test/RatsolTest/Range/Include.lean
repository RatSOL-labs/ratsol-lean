import RatsolTest.Range.Fields

/-!
# Range example: `include`

`include(x)` widens the range `[low, high]` to contain `x`. Its Yul checks `frozen`, then branches on
`lt(x, low)`: one branch writes `low`, the other writes `high` if `gt(x, high)`. Both fields share
slot 0, so each write reads the slot, clears its own half with a mask and puts `x` in. Then
`assert(low <= high)` reads slot 0 again. The theorems run `callDispatcher` on Range's complete
runtime Yul, with symbolic storage `σ`, caller and argument `x` (a clean `uint128`), and fuel 100.
`word σ k` is the word in slot `k`; the fields are those of `RatsolTest.Range.Fields`.

Each theorem assumes `frozen` is clear and starts from a range with `low ≤ high`, the invariant the
constructor sets up and `include` keeps:

- `includeBelow`: for `x < low`, slot 0 becomes the old word with `low` set to `x`, and
  `includeBelowKeepsOtherSlots`: every other slot is unchanged.
- `includeAbove`: for `x > high`, slot 0 becomes the old word with `high` set to `x`, and
  `includeAboveKeepsOtherSlots`: every other slot is unchanged.
- `includeInside`: for `low ≤ x ≤ high`, the storage is unchanged.
- `includeBelowFields` and `includeAboveFields` read the written word back as fields: the written
  field holds `x`, and the other field of the slot keeps its value. They follow from the first
  theorems and the packed field lemmas alone.
- `includeWidens` puts the three branches together: the new range contains `x` and the old range,
  so `low ≤ high` still holds after the call.

All three branches end without a revert, so from such a state the `assert` never fails. It can
fail only when storage already breaks the invariant:

- `includeBrokenRangePanics`: for `high < x < low`, `include` writes `low := x`, the `assert` sees
  `low > high` and the call reverts with `Panic(0x01)`.

Calls that revert before any write: `includeFrozenReverts` (`frozen` set, `Error("frozen")`),
`includeValueReverts` (`include` is not payable) and `includeDirtyReverts` (an argument word that is
not a `uint128`).

Every theorem that runs the code is proved by symbolic execution alone (`vc_prove`), which reads
the masks and the field writes as arithmetic; `includeBelowFields`, `includeAboveFields`,
`includeWidens` and `mutantIncludeInsideShrinks` follow from them.

Control: `mutantIncludeSetsHigh` proves that `RangeBuggy`, whose `else` branch does not compare `x`
with `high`, writes any `x ≥ low` to `high`; `mutantIncludeInsideShrinks`: for `low ≤ x < high` it
lowers `high`, where `includeInside` keeps the storage. So `includeInside` depends on the nested `if`.
-/

namespace RatsolTest.Range

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout

/-! ## `x` below the range: `low` is written -/

/-- For `x < low`, slot 0 becomes the old word with `low` set to `x`. -/
theorem includeBelow (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 128)
    (hnf : frozenField.get (word σ 1) = 0) (hlt : x < lowField.get (word σ 0))
    (hinv : lowField.get (word σ 0) ≤ highField.get (word σ 0)) :
    slotAfter (.ofNat 0) (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selInclude [x])))
      = some (.ofNat (lowField.set (word σ 0) x)) := by
  vc_prove

#assert_proved includeBelow

/-- For `x < low`, every slot other than slot 0 is unchanged. -/
theorem includeBelowKeepsOtherSlots (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 128)
    (hnf : frozenField.get (word σ 1) = 0) (hlt : x < lowField.get (word σ 0))
    (hinv : lowField.get (word σ 0) ≤ highField.get (word σ 0)) (k : UInt256) (hk : k ≠ .ofNat 0) :
    slotAfter k (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selInclude [x])))
      = some ((σ.find? k).getD (.ofNat 0)) := by
  vc_prove

#assert_proved includeBelowKeepsOtherSlots

/-! ## `x` above the range: `high` is written -/

set_option maxHeartbeats 400000 in
/-- For `x > high`, slot 0 becomes the old word with `high` set to `x`. -/
theorem includeAbove (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 128)
    (hnf : frozenField.get (word σ 1) = 0) (hgt : highField.get (word σ 0) < x)
    (hinv : lowField.get (word σ 0) ≤ highField.get (word σ 0)) :
    slotAfter (.ofNat 0) (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selInclude [x])))
      = some (.ofNat (highField.set (word σ 0) x)) := by
  vc_prove

#assert_proved includeAbove

/-- For `x > high`, every slot other than slot 0 is unchanged. -/
theorem includeAboveKeepsOtherSlots (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 128)
    (hnf : frozenField.get (word σ 1) = 0) (hgt : highField.get (word σ 0) < x)
    (hinv : lowField.get (word σ 0) ≤ highField.get (word σ 0)) (k : UInt256) (hk : k ≠ .ofNat 0) :
    slotAfter k (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selInclude [x])))
      = some ((σ.find? k).getD (.ofNat 0)) := by
  vc_prove

#assert_proved includeAboveKeepsOtherSlots

/-! ## `x` inside the range: nothing is written -/

/-- For `low ≤ x ≤ high`, the storage is unchanged. -/
theorem includeInside (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 128)
    (hnf : frozenField.get (word σ 1) = 0) (hlo : lowField.get (word σ 0) ≤ x)
    (hhi : x ≤ highField.get (word σ 0)) :
    storageAfter (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selInclude [x]))) = some σ := by
  vc_prove

#assert_proved includeInside

/-! ## The written word, read back as fields -/

/-- Reading a field from the word stored after a write of `f`. -/
private theorem get_toNat_set (f g : Field) (hf : f.offset + f.size ≤ 32) (w v : Nat) (hw : w < 2 ^ 256) :
    g.get (UInt256.ofNat (f.set w v)).toNat = g.get (f.set w v) := by
  rw [toNat_ofNat, Nat.mod_eq_of_lt (f.set_lt hf w v hw)]

/-- For `x < low`, `low` becomes `x` and `high` keeps its value. -/
theorem includeBelowFields (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 128)
    (hnf : frozenField.get (word σ 1) = 0) (hlt : x < lowField.get (word σ 0))
    (hinv : lowField.get (word σ 0) ≤ highField.get (word σ 0)) :
    let v := slotAfter (.ofNat 0) (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selInclude [x])))
    v.map (lowField.get ·.toNat) = some x
      ∧ v.map (highField.get ·.toNat) = some (highField.get (word σ 0)) := by
  intro v
  have hm : x % 2 ^ (8 * lowField.size) = x := Nat.mod_eq_of_lt hx
  simp only [v, includeBelow σ caller x hx hnf hlt hinv, Option.map_some,
    get_toNat_set lowField _ (by decide) _ _ (word_lt σ 0), Field.get_set_self,
    Field.get_set_of_disjoint lowField_disjoint_highField, hm, and_self]

#assert_proved includeBelowFields

/-- For `x > high`, `high` becomes `x` and `low` keeps its value. -/
theorem includeAboveFields (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 128)
    (hnf : frozenField.get (word σ 1) = 0) (hgt : highField.get (word σ 0) < x)
    (hinv : lowField.get (word σ 0) ≤ highField.get (word σ 0)) :
    let v := slotAfter (.ofNat 0) (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selInclude [x])))
    v.map (lowField.get ·.toNat) = some (lowField.get (word σ 0))
      ∧ v.map (highField.get ·.toNat) = some x := by
  intro v
  have hm : x % 2 ^ (8 * highField.size) = x := Nat.mod_eq_of_lt hx
  simp only [v, includeAbove σ caller x hx hnf hgt hinv, Option.map_some,
    get_toNat_set highField _ (by decide) _ _ (word_lt σ 0), Field.get_set_self,
    Field.get_set_of_disjoint lowField_disjoint_highField.symm, hm, and_self]

#assert_proved includeAboveFields

/-- From a range with `low ≤ high` and `frozen` clear, `include(x)` succeeds, and the new range
`[low', high']` contains `x` and the old range. So `low' ≤ high'`: `include` keeps the invariant. -/
theorem includeWidens (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 128)
    (hnf : frozenField.get (word σ 1) = 0)
    (hinv : lowField.get (word σ 0) ≤ highField.get (word σ 0)) :
    ∃ w, slotAfter (.ofNat 0) (callDispatcher 100 .none
        (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selInclude [x]))) = some w
      ∧ lowField.get w.toNat ≤ x ∧ x ≤ highField.get w.toNat
      ∧ lowField.get w.toNat ≤ lowField.get (word σ 0)
      ∧ highField.get (word σ 0) ≤ highField.get w.toNat := by
  have hw0 := word_lt σ 0
  by_cases hlt : x < lowField.get (word σ 0)
  · have hm : x % 2 ^ (8 * lowField.size) = x := Nat.mod_eq_of_lt hx
    refine ⟨_, includeBelow σ caller x hx hnf hlt hinv, ?_⟩
    rw [get_toNat_set lowField _ (by decide) _ _ hw0, get_toNat_set lowField _ (by decide) _ _ hw0,
      Field.get_set_self, Field.get_set_of_disjoint lowField_disjoint_highField, hm]
    omega
  by_cases hgt : highField.get (word σ 0) < x
  · have hm : x % 2 ^ (8 * highField.size) = x := Nat.mod_eq_of_lt hx
    refine ⟨_, includeAbove σ caller x hx hnf hgt hinv, ?_⟩
    rw [get_toNat_set highField _ (by decide) _ _ hw0, get_toNat_set highField _ (by decide) _ _ hw0,
      Field.get_set_self, Field.get_set_of_disjoint lowField_disjoint_highField.symm, hm]
    omega
  · refine ⟨.ofNat (word σ 0), ?_, ?_⟩
    · simp only [slotAfter, includeInside σ caller x hx hnf (by omega) (by omega), Option.map_some,
        getD_find?_eq_word]
    · rw [toNat_ofNat, Nat.mod_eq_of_lt hw0]
      omega

#assert_proved includeWidens


/-! ## Calls that revert -/

/-- A stored range with `high < x < low` breaks the invariant: `include` writes `low := x`, which is
still above `high`, and the `assert` reverts with `Panic(0x01)`. -/
theorem includeBrokenRangePanics (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 128)
    (hnf : frozenField.get (word σ 1) = 0) (hhi : highField.get (word σ 0) < x)
    (hlo : x < lowField.get (word σ 0)) :
    revertData (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selInclude [x])))
      = some (panicData panicAssert) := by
  vc_prove

#assert_proved includeBrokenRangePanics

/-- With `frozen` set (any non-zero byte), `include` reverts with `Error("frozen")`. -/
theorem includeFrozenReverts (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 128)
    (hf : frozenField.get (word σ 1) ≠ 0) :
    revertData (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selInclude [x])))
      = some (errorData (utf8 "frozen")) := by
  vc_prove

#assert_proved includeFrozenReverts

/-- `include` is not payable: any `msg.value ≠ 0` reverts. -/
theorem includeValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256) (x : Nat)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith rangeCode σ caller value (calldataOf selInclude [x]))) = true := by
  vc_prove

#assert_proved includeValueReverts

/-- An argument word with a non-zero bit above bit 127 is not a `uint128`: the call reverts. -/
theorem includeDirtyReverts (σ : Storage) (caller : AccountAddress) (n : Nat) (hn : n < 2 ^ 256)
    (hd : 2 ^ 128 ≤ n) :
    callReverted (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selInclude [n]))) = true := by
  vc_prove

#assert_proved includeDirtyReverts

/-! ## Control: the mutant -/

/-- In `RangeBuggy`, any `x ≥ low` is written to `high`, even inside the range. -/
theorem mutantIncludeSetsHigh (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 128)
    (hnf : frozenField.get (word σ 1) = 0) (hlo : lowField.get (word σ 0) ≤ x) :
    slotAfter (.ofNat 0) (callDispatcher 100 .none
      (txStateWith rangeBuggyCode σ caller ⟨0⟩ (calldataOf selInclude [x])))
      = some (.ofNat (highField.set (word σ 0) x)) := by
  vc_prove

#assert_proved mutantIncludeSetsHigh

/-- So for `low ≤ x < high` the mutant lowers `high` to `x`, where `includeInside` proves that
`Range` leaves the storage as it was. -/
theorem mutantIncludeInsideShrinks (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 128)
    (hnf : frozenField.get (word σ 1) = 0) (hlo : lowField.get (word σ 0) ≤ x)
    (hhi : x < highField.get (word σ 0)) :
    (slotAfter (.ofNat 0) (callDispatcher 100 .none
      (txStateWith rangeBuggyCode σ caller ⟨0⟩ (calldataOf selInclude [x])))).map (highField.get ·.toNat)
      = some x ∧ x < highField.get (word σ 0) := by
  have hm : x % 2 ^ (8 * highField.size) = x := Nat.mod_eq_of_lt hx
  simp only [mutantIncludeSetsHigh σ caller x hx hnf hlo, Option.map_some,
    get_toNat_set highField _ (by decide) _ _ (word_lt σ 0), Field.get_set_self, hm]
  exact ⟨trivial, hhi⟩

#assert_proved mutantIncludeInsideShrinks

end RatsolTest.Range
