import RatsolTest.Range.Fields

/-!
# Range example: `setFrozen`

`setFrozen(f)` lets the keeper set or clear `frozen`. Its Yul checks that the argument is a clean
`bool`, reads slot 1 once, compares the caller with the `keeper` bits of that word, and writes the
`frozen` byte back with a mask that keeps the address below it. The theorems run `callDispatcher`
on Range's complete runtime Yul, with symbolic storage `σ`, caller and flag `f`, and fuel 100.

- `setFrozenByKeeper`: called by the keeper, slot 1 becomes the old word with `frozen` set to `f`;
  `setFrozenKeepsOtherSlots`: every other slot is unchanged.
- `setFrozenFields`: read back as fields, `frozen` holds `f` and `keeper` keeps its value. It follows
  from `setFrozenByKeeper` and the packed field lemmas alone.
- `setFrozenNotKeeperReverts`: anyone else reverts with `Error("not keeper")`.
- `setFrozenDirtyBoolReverts`: an argument word other than 0 or 1 is not a `bool`, and the call
  reverts. `setFrozenValueReverts`: `setFrozen` is not payable.
-/

namespace RatsolTest.Range

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Called by the keeper, `setFrozen(f)` sets the `frozen` byte of slot 1 to `f`. -/
theorem setFrozenByKeeper (σ : Storage) (caller : AccountAddress) (f : Bool)
    (hk : caller.val = keeperField.get (word σ 1)) :
    slotAfter (.ofNat 1) (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selSetFrozen [f.toNat])))
      = some (.ofNat (frozenField.set (word σ 1) f.toNat)) := by
  have h1 := getD_find?_eq_word σ 1
  have hw1 := word_lt σ 1
  simp only [keeperField, frozenField, Field.get, Field.set, Nat.reduceMul] at hk ⊢
  generalize word σ 1 = w1 at *
  have hcv := addr_lt caller
  have hk' : (caller.val = bits w1 0 160) = True := eq_true hk
  have hS0 := setBits_lt w1 160 8 0 256 hw1 (by decide)
  have hS1 := setBits_lt w1 160 8 1 256 hw1 (by decide)
  simp only [slotAfter, storageAfter, callDispatcher, txStateWith, rangeCode, selSetFrozen]
  cases f
  · yul_exec [h1, mod_word hw1, mod_word (show caller.val < 2 ^ 256 by omega), and_mod_word hw1, hk',
      and_keeper, bits_mod_160, write_frozen_false hw1, mod_word hS0, Account.getD_find?_updateStorage]
  · yul_exec [h1, mod_word hw1, mod_word (show caller.val < 2 ^ 256 by omega), and_mod_word hw1, hk',
      and_keeper, bits_mod_160, write_frozen_true hw1, mod_word hS1, Account.getD_find?_updateStorage]

#assert_proved setFrozenByKeeper

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Called by the keeper, `setFrozen(f)` leaves every slot other than slot 1 unchanged. -/
theorem setFrozenKeepsOtherSlots (σ : Storage) (caller : AccountAddress) (f : Bool)
    (hk : caller.val = keeperField.get (word σ 1)) (k : UInt256) (hk1 : k ≠ .ofNat 1) :
    slotAfter k (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selSetFrozen [f.toNat])))
      = some ((σ.find? k).getD (.ofNat 0)) := by
  have h1 := getD_find?_eq_word σ 1
  have hw1 := word_lt σ 1
  simp only [keeperField, Field.get, Nat.reduceMul] at hk
  generalize word σ 1 = w1 at *
  have hcv := addr_lt caller
  have hk' : (caller.val = bits w1 0 160) = True := eq_true hk
  simp only [slotAfter, storageAfter, callDispatcher, txStateWith, rangeCode, selSetFrozen]
  cases f
  · yul_exec [h1, mod_word hw1, mod_word (show caller.val < 2 ^ 256 by omega), and_mod_word hw1, hk',
      and_keeper, bits_mod_160, write_frozen_false hw1, Account.find?_updateStorage_of_ne _ _ hk1]
  · yul_exec [h1, mod_word hw1, mod_word (show caller.val < 2 ^ 256 by omega), and_mod_word hw1, hk',
      and_keeper, bits_mod_160, write_frozen_true hw1, Account.find?_updateStorage_of_ne _ _ hk1]

#assert_proved setFrozenKeepsOtherSlots

/-- Called by the keeper, `setFrozen(f)` makes `frozen` hold `f` and keeps `keeper`. -/
theorem setFrozenFields (σ : Storage) (caller : AccountAddress) (f : Bool)
    (hk : caller.val = keeperField.get (word σ 1)) :
    let v := slotAfter (.ofNat 1) (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selSetFrozen [f.toNat])))
    v.map (frozenField.get ·.toNat) = some f.toNat
      ∧ v.map (keeperField.get ·.toNat) = some (keeperField.get (word σ 1)) := by
  intro v
  have hm : f.toNat % 2 ^ (8 * frozenField.size) = f.toNat :=
    Nat.mod_eq_of_lt (by cases f <;> decide)
  simp only [v, setFrozenByKeeper σ caller f hk, Option.map_some, toNat_ofNat,
    Nat.mod_eq_of_lt (frozenField.set_lt (by decide) _ f.toNat (word_lt σ 1)), Field.get_set_self,
    Field.get_set_of_disjoint keeperField_disjoint_frozenField.symm, hm, and_self]

#assert_proved setFrozenFields

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Called by anyone but the keeper, `setFrozen(f)` reverts with `Error("not keeper")`. -/
theorem setFrozenNotKeeperReverts (σ : Storage) (caller : AccountAddress) (f : Bool)
    (hk : caller.val ≠ keeperField.get (word σ 1)) :
    revertData (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selSetFrozen [f.toNat])))
      = some (errorData (utf8 "not keeper")) := by
  have h1 := getD_find?_eq_word σ 1
  have hw1 := word_lt σ 1
  simp only [keeperField, Field.get, Nat.reduceMul] at hk
  generalize word σ 1 = w1 at *
  have hcv := addr_lt caller
  have hk' : (caller.val = bits w1 0 160) = False := eq_false hk
  simp only [revertData, callDispatcher, txStateWith, rangeCode, selSetFrozen]
  cases f <;> yul_exec [h1, mod_word hw1, mod_word (show caller.val < 2 ^ 256 by omega), hk', and_keeper,
    bits_mod_160] <;>
  -- The selector word `shl(229, 4594637)`, as `yul_exec` leaves it; memory holds only the free
  -- memory pointer.
  rw [show (3963877391197344453575983046348115674221700746820753546331534351508065746944 : Nat)
      = errorSelector * 2 ^ 224 from rfl,
    error_H_return_at_free_pointer _ (.ofNat 0) (.ofNat 0) 128 10 _ (by norm_num)
      (by rw [mstore_memory_eq]; exact write_empty_64 _)
      (by simp only [mstore_activeWords, toNat_ofNat, Nat.reducePow, Nat.reduceMod, MachineState.M]; rfl)] <;>
  decide

#assert_proved setFrozenNotKeeperReverts

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- An argument word other than 0 or 1 is not a `bool`: the call reverts. -/
theorem setFrozenDirtyBoolReverts (σ : Storage) (caller : AccountAddress) (n : Nat) (hn : n < 2 ^ 256)
    (hd : 2 ≤ n) :
    callReverted (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selSetFrozen [n]))) = true := by
  have hz : (n = 0) = False := eq_false (by omega)
  have h1 : (n = 1) = False := eq_false (by omega)
  simp only [callReverted, callDispatcher, txStateWith, rangeCode, selSetFrozen]
  yul_exec [mod_word hn, hz, h1]

#assert_proved setFrozenDirtyBoolReverts

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `setFrozen` is not payable: any `msg.value ≠ 0` reverts. -/
theorem setFrozenValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256) (n : Nat)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith rangeCode σ caller value (calldataOf selSetFrozen [n]))) = true := by
  simp only [callReverted, callDispatcher, txStateWith, rangeCode, selSetFrozen]
  yul_exec [hv]

#assert_proved setFrozenValueReverts

end RatsolTest.Range
