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

Control: `mutantIncludeSetsHigh` proves that `RangeBuggy`, whose `else` branch does not compare `x`
with `high`, writes any `x ≥ low` to `high`; `mutantIncludeInsideShrinks`: for `low ≤ x < high` it
lowers `high`, where `includeInside` keeps the storage. So `includeInside` depends on the nested `if`.
-/

namespace RatsolTest.Range

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout

/-! ## `x` below the range: `low` is written -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- For `x < low`, slot 0 becomes the old word with `low` set to `x`. -/
theorem includeBelow (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 128)
    (hnf : frozenField.get (word σ 1) = 0) (hlt : x < lowField.get (word σ 0))
    (hinv : lowField.get (word σ 0) ≤ highField.get (word σ 0)) :
    slotAfter (.ofNat 0) (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selInclude [x])))
      = some (.ofNat (lowField.set (word σ 0) x)) := by
  have h0 := getD_find?_eq_word σ 0
  have h1 := getD_find?_eq_word σ 1
  have hw0 := word_lt σ 0
  have hw1 := word_lt σ 1
  simp only [lowField, highField, frozenField, Field.get, Field.set, Nat.reduceMul] at hnf hlt hinv ⊢
  generalize word σ 0 = w0 at *
  generalize word σ 1 = w1 at *
  have hS := setBits_lt w0 0 128 x 256 hw0 (by decide)
  have hx128 : x % 2 ^ 128 = x := Nat.mod_eq_of_lt hx
  have hxb : bits x 0 128 = x := by unfold bits; rw [Nat.pow_zero, Nat.div_one]; exact hx128
  have hle : (bits w0 0 128 ≤ x) = False := eq_false (by omega)
  have hgt : (bits w0 128 128 < x) = False := eq_false (by omega)
  simp only [Nat.reducePow] at hx128
  simp only [slotAfter, storageAfter, callDispatcher, txStateWith, rangeCode, selInclude]
  yul_exec [h0, h1, mod_word (show x < 2 ^ 256 by omega), hx128, hxb, mod_word hw0, mod_word hw1,
    mod_word hS, shr_mod_word hw1, and_mod_word hw0, hle, hgt, hnf, and_low, bits_mod_128,
    bits_mod_8, shr_and_frozen, shr_high hS, write_low hw0 hx, bits_setBits_self,
    bits_setBits_of_disjoint, Account.getD_find?_updateStorage]

#assert_proved includeBelow

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- For `x < low`, every slot other than slot 0 is unchanged. -/
theorem includeBelowKeepsOtherSlots (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 128)
    (hnf : frozenField.get (word σ 1) = 0) (hlt : x < lowField.get (word σ 0))
    (hinv : lowField.get (word σ 0) ≤ highField.get (word σ 0)) (k : UInt256) (hk : k ≠ .ofNat 0) :
    slotAfter k (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selInclude [x])))
      = some ((σ.find? k).getD (.ofNat 0)) := by
  have h0 := getD_find?_eq_word σ 0
  have h1 := getD_find?_eq_word σ 1
  have hw0 := word_lt σ 0
  have hw1 := word_lt σ 1
  simp only [lowField, highField, frozenField, Field.get, Nat.reduceMul] at hnf hlt hinv
  generalize word σ 0 = w0 at *
  generalize word σ 1 = w1 at *
  have hS := setBits_lt w0 0 128 x 256 hw0 (by decide)
  have hx128 : x % 2 ^ 128 = x := Nat.mod_eq_of_lt hx
  have hxb : bits x 0 128 = x := by unfold bits; rw [Nat.pow_zero, Nat.div_one]; exact hx128
  have hle : (bits w0 0 128 ≤ x) = False := eq_false (by omega)
  have hgt : (bits w0 128 128 < x) = False := eq_false (by omega)
  simp only [Nat.reducePow] at hx128
  simp only [slotAfter, storageAfter, callDispatcher, txStateWith, rangeCode, selInclude]
  yul_exec [h0, h1, mod_word (show x < 2 ^ 256 by omega), hx128, hxb, mod_word hw0, mod_word hw1,
    mod_word hS, shr_mod_word hw1, and_mod_word hw0, hle, hgt, hnf, and_low, bits_mod_128,
    bits_mod_8, shr_and_frozen, shr_high hS, write_low hw0 hx, bits_setBits_self,
    bits_setBits_of_disjoint, Account.getD_find?_updateStorage, Account.find?_updateStorage_of_ne _ _ hk]

#assert_proved includeBelowKeepsOtherSlots

/-! ## `x` above the range: `high` is written -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- For `x > high`, slot 0 becomes the old word with `high` set to `x`. -/
theorem includeAbove (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 128)
    (hnf : frozenField.get (word σ 1) = 0) (hgt : highField.get (word σ 0) < x)
    (hinv : lowField.get (word σ 0) ≤ highField.get (word σ 0)) :
    slotAfter (.ofNat 0) (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selInclude [x])))
      = some (.ofNat (highField.set (word σ 0) x)) := by
  have h0 := getD_find?_eq_word σ 0
  have h1 := getD_find?_eq_word σ 1
  have hw0 := word_lt σ 0
  have hw1 := word_lt σ 1
  simp only [lowField, highField, frozenField, Field.get, Field.set, Nat.reduceMul] at hnf hgt hinv ⊢
  generalize word σ 0 = w0 at *
  generalize word σ 1 = w1 at *
  have hS := setBits_lt w0 128 128 x 256 hw0 (by decide)
  have hx128 : x % 2 ^ 128 = x := Nat.mod_eq_of_lt hx
  have hxb : bits x 0 128 = x := by unfold bits; rw [Nat.pow_zero, Nat.div_one]; exact hx128
  have hle : (bits w0 0 128 ≤ x) = True := eq_true (by omega)
  have hgt' : (bits w0 128 128 < x) = True := eq_true hgt
  have hlo : (x < bits w0 0 128) = False := eq_false (by omega)
  simp only [Nat.reducePow] at hx128
  simp only [slotAfter, storageAfter, callDispatcher, txStateWith, rangeCode, selInclude]
  yul_exec [h0, h1, mod_word (show x < 2 ^ 256 by omega), hx128, hxb, mod_word hw0, mod_word hw1,
    mod_word hS, shr_mod_word hw1, mod_and_mod_word, hle, hgt', hlo, hnf, and_low, bits_mod_128,
    bits_mod_8, shr_and_frozen, shr_high hS, shr_high hw0, write_high hw0 x, bits_setBits_self,
    bits_setBits_of_disjoint, Account.getD_find?_updateStorage]

#assert_proved includeAbove

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- For `x > high`, every slot other than slot 0 is unchanged. -/
theorem includeAboveKeepsOtherSlots (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 128)
    (hnf : frozenField.get (word σ 1) = 0) (hgt : highField.get (word σ 0) < x)
    (hinv : lowField.get (word σ 0) ≤ highField.get (word σ 0)) (k : UInt256) (hk : k ≠ .ofNat 0) :
    slotAfter k (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selInclude [x])))
      = some ((σ.find? k).getD (.ofNat 0)) := by
  have h0 := getD_find?_eq_word σ 0
  have h1 := getD_find?_eq_word σ 1
  have hw0 := word_lt σ 0
  have hw1 := word_lt σ 1
  simp only [lowField, highField, frozenField, Field.get, Nat.reduceMul] at hnf hgt hinv
  generalize word σ 0 = w0 at *
  generalize word σ 1 = w1 at *
  have hS := setBits_lt w0 128 128 x 256 hw0 (by decide)
  have hx128 : x % 2 ^ 128 = x := Nat.mod_eq_of_lt hx
  have hxb : bits x 0 128 = x := by unfold bits; rw [Nat.pow_zero, Nat.div_one]; exact hx128
  have hle : (bits w0 0 128 ≤ x) = True := eq_true (by omega)
  have hgt' : (bits w0 128 128 < x) = True := eq_true hgt
  have hlo : (x < bits w0 0 128) = False := eq_false (by omega)
  simp only [Nat.reducePow] at hx128
  simp only [slotAfter, storageAfter, callDispatcher, txStateWith, rangeCode, selInclude]
  yul_exec [h0, h1, mod_word (show x < 2 ^ 256 by omega), hx128, hxb, mod_word hw0, mod_word hw1,
    mod_word hS, shr_mod_word hw1, mod_and_mod_word, hle, hgt', hlo, hnf, and_low, bits_mod_128,
    bits_mod_8, shr_and_frozen, shr_high hS, shr_high hw0, write_high hw0 x, bits_setBits_self,
    bits_setBits_of_disjoint, Account.getD_find?_updateStorage, Account.find?_updateStorage_of_ne _ _ hk]

#assert_proved includeAboveKeepsOtherSlots

/-! ## `x` inside the range: nothing is written -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- For `low ≤ x ≤ high`, the storage is unchanged. -/
theorem includeInside (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 128)
    (hnf : frozenField.get (word σ 1) = 0) (hlo : lowField.get (word σ 0) ≤ x)
    (hhi : x ≤ highField.get (word σ 0)) :
    storageAfter (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selInclude [x]))) = some σ := by
  have h0 := getD_find?_eq_word σ 0
  have h1 := getD_find?_eq_word σ 1
  have hw0 := word_lt σ 0
  have hw1 := word_lt σ 1
  simp only [lowField, highField, frozenField, Field.get, Nat.reduceMul] at hnf hlo hhi
  generalize word σ 0 = w0 at *
  generalize word σ 1 = w1 at *
  have hx128 : x % 2 ^ 128 = x := Nat.mod_eq_of_lt hx
  have hxb : bits x 0 128 = x := by unfold bits; rw [Nat.pow_zero, Nat.div_one]; exact hx128
  have hle : (bits w0 0 128 ≤ x) = True := eq_true hlo
  have hlo' : (x < bits w0 0 128) = False := eq_false (by omega)
  have hgt : (bits w0 128 128 < x) = False := eq_false (by omega)
  have hinv : (bits w0 128 128 < bits w0 0 128) = False := eq_false (by omega)
  simp only [Nat.reducePow] at hx128
  simp only [storageAfter, callDispatcher, txStateWith, rangeCode, selInclude]
  yul_exec [h0, h1, mod_word (show x < 2 ^ 256 by omega), hx128, hxb, mod_word hw0, mod_word hw1,
    shr_mod_word hw1, hle, hlo', hgt, hinv, hnf, and_low, bits_mod_128, bits_mod_8, shr_and_frozen,
    shr_high hw0]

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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- A stored range with `high < x < low` breaks the invariant: `include` writes `low := x`, which is
still above `high`, and the `assert` reverts with `Panic(0x01)`. -/
theorem includeBrokenRangePanics (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 128)
    (hnf : frozenField.get (word σ 1) = 0) (hhi : highField.get (word σ 0) < x)
    (hlo : x < lowField.get (word σ 0)) :
    revertData (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selInclude [x])))
      = some (panicData panicAssert) := by
  have h0 := getD_find?_eq_word σ 0
  have h1 := getD_find?_eq_word σ 1
  have hw0 := word_lt σ 0
  have hw1 := word_lt σ 1
  simp only [lowField, highField, frozenField, Field.get, Nat.reduceMul] at hnf hlo hhi
  generalize word σ 0 = w0 at *
  generalize word σ 1 = w1 at *
  have hS := setBits_lt w0 0 128 x 256 hw0 (by decide)
  have hx128 : x % 2 ^ 128 = x := Nat.mod_eq_of_lt hx
  have hxb : bits x 0 128 = x := by unfold bits; rw [Nat.pow_zero, Nat.div_one]; exact hx128
  have hle : (bits w0 0 128 ≤ x) = False := eq_false (by omega)
  have hgt : (bits w0 128 128 < x) = True := eq_true hhi
  simp only [Nat.reducePow] at hx128
  simp only [revertData, callDispatcher, txStateWith, rangeCode, selInclude]
  yul_exec [h0, h1, mod_word (show x < 2 ^ 256 by omega), hx128, hxb, mod_word hw0, mod_word hw1,
    mod_word hS, shr_mod_word hw1, and_mod_word hw0, hle, hgt, hnf, and_low, bits_mod_128,
    bits_mod_8, shr_and_frozen, shr_high hS, write_low hw0 hx, bits_setBits_self,
    bits_setBits_of_disjoint, Account.getD_find?_updateStorage]
  -- The selector word `shl(224, 0x4e487b71)`, as `yul_exec` leaves it.
  rw [show (35408467139433450592217433187231851964531694900788300625387963629091585785856 : Nat)
      = panicSelector * 2 ^ 224 from rfl]
  exact panic_H_return _ panicAssert

#assert_proved includeBrokenRangePanics

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- With `frozen` set (any non-zero byte), `include` reverts with `Error("frozen")`. -/
theorem includeFrozenReverts (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 128)
    (hf : frozenField.get (word σ 1) ≠ 0) :
    revertData (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selInclude [x])))
      = some (errorData (utf8 "frozen")) := by
  have h1 := getD_find?_eq_word σ 1
  have hw1 := word_lt σ 1
  simp only [frozenField, Field.get, Nat.reduceMul] at hf
  generalize word σ 1 = w1 at *
  have hx128 : x % 2 ^ 128 = x := Nat.mod_eq_of_lt hx
  have hxb : bits x 0 128 = x := by unfold bits; rw [Nat.pow_zero, Nat.div_one]; exact hx128
  have hf' : (bits w1 160 8 = 0) = False := eq_false hf
  simp only [revertData, callDispatcher, txStateWith, rangeCode, selInclude]
  yul_exec [h1, mod_word (show x < 2 ^ 256 by omega), hxb, mod_word hw1, shr_mod_word hw1, hf', and_low,
    bits_mod_128, bits_mod_8, shr_and_frozen]
  -- The selector word `shl(229, 4594637)`, as `yul_exec` leaves it; memory holds only the free
  -- memory pointer.
  rw [show (3963877391197344453575983046348115674221700746820753546331534351508065746944 : Nat)
      = errorSelector * 2 ^ 224 from rfl,
    error_H_return_at_free_pointer _ (.ofNat 0) (.ofNat 0) 128 6 _ (by norm_num)
      (by rw [mstore_memory_eq]; exact write_empty_64 _)
      (by simp only [mstore_activeWords, toNat_ofNat, Nat.reducePow, Nat.reduceMod, MachineState.M]; rfl)]
  decide

#assert_proved includeFrozenReverts

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `include` is not payable: any `msg.value ≠ 0` reverts. -/
theorem includeValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256) (x : Nat)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith rangeCode σ caller value (calldataOf selInclude [x]))) = true := by
  simp only [callReverted, callDispatcher, txStateWith, rangeCode, selInclude]
  yul_exec [hv]

#assert_proved includeValueReverts

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- An argument word with a non-zero bit above bit 127 is not a `uint128`: the call reverts. -/
theorem includeDirtyReverts (σ : Storage) (caller : AccountAddress) (n : Nat) (hn : n < 2 ^ 256)
    (hd : 2 ^ 128 ≤ n) :
    callReverted (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selInclude [n]))) = true := by
  have hdirty : (n = bits n 0 128) = False :=
    eq_false fun h => absurd (h ▸ bits_lt n 0 128 : n < 2 ^ 128) (by omega)
  simp only [callReverted, callDispatcher, txStateWith, rangeCode, selInclude]
  yul_exec [mod_word hn, and_low, bits_mod_128, hdirty]

#assert_proved includeDirtyReverts

/-! ## Control: the mutant -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- In `RangeBuggy`, any `x ≥ low` is written to `high`, even inside the range. -/
theorem mutantIncludeSetsHigh (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 128)
    (hnf : frozenField.get (word σ 1) = 0) (hlo : lowField.get (word σ 0) ≤ x) :
    slotAfter (.ofNat 0) (callDispatcher 100 .none
      (txStateWith rangeBuggyCode σ caller ⟨0⟩ (calldataOf selInclude [x])))
      = some (.ofNat (highField.set (word σ 0) x)) := by
  have h0 := getD_find?_eq_word σ 0
  have h1 := getD_find?_eq_word σ 1
  have hw0 := word_lt σ 0
  have hw1 := word_lt σ 1
  simp only [lowField, highField, frozenField, Field.get, Field.set, Nat.reduceMul] at hnf hlo ⊢
  generalize word σ 0 = w0 at *
  generalize word σ 1 = w1 at *
  have hS := setBits_lt w0 128 128 x 256 hw0 (by decide)
  have hx128 : x % 2 ^ 128 = x := Nat.mod_eq_of_lt hx
  have hxb : bits x 0 128 = x := by unfold bits; rw [Nat.pow_zero, Nat.div_one]; exact hx128
  have hle : (bits w0 0 128 ≤ x) = True := eq_true hlo
  have hlo' : (x < bits w0 0 128) = False := eq_false (by omega)
  simp only [Nat.reducePow] at hx128
  simp only [slotAfter, storageAfter, callDispatcher, txStateWith, rangeBuggyCode, selInclude]
  yul_exec [h0, h1, mod_word (show x < 2 ^ 256 by omega), hx128, hxb, mod_word hw0, mod_word hw1,
    mod_word hS, shr_mod_word hw1, mod_and_mod_word, hle, hlo', hnf, and_low, bits_mod_128,
    bits_mod_8, shr_and_frozen, shr_high hS, write_high hw0 x, bits_setBits_self,
    bits_setBits_of_disjoint, Account.getD_find?_updateStorage]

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
