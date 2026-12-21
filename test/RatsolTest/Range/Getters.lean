import RatsolTest.Range.Fields

/-!
# Range example: the getters

With `msg.value = 0` and for any caller, each public getter returns its field of the packed slot,
ABI-encoded as 32 bytes:

- `dispatcherLowGetter` and `dispatcherHighGetter`: `low()` and `high()` return the two halves of
  slot 0, read with a mask and with a shift;
- `dispatcherKeeperGetter`: `keeper()` returns the low 160 bits of slot 1;
- `dispatcherFrozenGetter`: `frozen()` returns 1 if the `frozen` byte of slot 1 is not zero and 0
  otherwise: a stored byte other than 0 or 1 still reads as `true`.

So the fields the `include` and `setFrozen` theorems talk about are the ones the contract itself
reports. `low()`, `high()` and `keeper()` write their result at the free memory pointer, which they
read with `mload(64)`; `frozen()` writes at `128` directly.

Each getter also leaves the storage as it was (`dispatcherLowGetterKeeps`, ...) and reverts for any
`msg.value ≠ 0` (`dispatcherLowGetterValueReverts`, ...).
-/

namespace RatsolTest.Range

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `low()` returns the `low` bits of slot 0, ABI-encoded as 32 bytes. -/
theorem dispatcherLowGetter (σ : Storage) (caller : AccountAddress) :
    returnData (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selLow [])))
      = some (UInt256.ofNat (lowField.get (word σ 0))).toByteArray := by
  have h0 := getD_find?_eq_word σ 0
  have hw0 := word_lt σ 0
  simp only [lowField, Field.get, Nat.reduceMul]
  generalize word σ 0 = w0 at *
  simp only [returnData, callDispatcher, txStateWith, rangeCode, selLow]
  yul_exec [MachineState.mload, lookupMemory_free_pointer, h0, mod_word hw0, and_low, bits_mod_128]
  rw [evmReturn_H_return, mstore_memory _ _ _ (by rw [free_pointer_memory _ rfl, size_three_words]; decide),
    free_pointer_memory _ rfl]
  exact readWithPadding_append _ _ 128 (by simp [ByteArray.size_append, size_toByteArray, size_zeroesNat])
    (size_toByteArray _)

#assert_proved dispatcherLowGetter

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `high()` returns the `high` bits of slot 0, ABI-encoded as 32 bytes. -/
theorem dispatcherHighGetter (σ : Storage) (caller : AccountAddress) :
    returnData (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selHigh [])))
      = some (UInt256.ofNat (highField.get (word σ 0))).toByteArray := by
  have h0 := getD_find?_eq_word σ 0
  have hw0 := word_lt σ 0
  simp only [highField, Field.get, Nat.reduceMul]
  generalize word σ 0 = w0 at *
  simp only [returnData, callDispatcher, txStateWith, rangeCode, selHigh]
  yul_exec [MachineState.mload, lookupMemory_free_pointer, h0, mod_word hw0, shr_high hw0, bits_mod_128]
  rw [evmReturn_H_return, mstore_memory _ _ _ (by rw [free_pointer_memory _ rfl, size_three_words]; decide),
    free_pointer_memory _ rfl]
  exact readWithPadding_append _ _ 128 (by simp [ByteArray.size_append, size_toByteArray, size_zeroesNat])
    (size_toByteArray _)

#assert_proved dispatcherHighGetter

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `keeper()` returns the `keeper` bits of slot 1, ABI-encoded as 32 bytes. -/
theorem dispatcherKeeperGetter (σ : Storage) (caller : AccountAddress) :
    returnData (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selKeeper [])))
      = some (UInt256.ofNat (keeperField.get (word σ 1))).toByteArray := by
  have h1 := getD_find?_eq_word σ 1
  have hw1 := word_lt σ 1
  simp only [keeperField, Field.get, Nat.reduceMul]
  generalize word σ 1 = w1 at *
  simp only [returnData, callDispatcher, txStateWith, rangeCode, selKeeper]
  yul_exec [MachineState.mload, lookupMemory_free_pointer, h1, mod_word hw1, and_keeper, bits_mod_160]
  rw [evmReturn_H_return, mstore_memory _ _ _ (by rw [free_pointer_memory _ rfl, size_three_words]; decide),
    free_pointer_memory _ rfl]
  exact readWithPadding_append _ _ 128 (by simp [ByteArray.size_append, size_toByteArray, size_zeroesNat])
    (size_toByteArray _)

#assert_proved dispatcherKeeperGetter

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `frozen()` returns `true` (1) if the `frozen` byte of slot 1 is not zero, else `false` (0). -/
theorem dispatcherFrozenGetter (σ : Storage) (caller : AccountAddress) :
    returnData (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selFrozen [])))
      = some (if frozenField.get (word σ 1) = 0 then UInt256.ofNat 0 else UInt256.ofNat 1).toByteArray := by
  have h1 := getD_find?_eq_word σ 1
  have hw1 := word_lt σ 1
  simp only [frozenField, Field.get, Nat.reduceMul]
  generalize word σ 1 = w1 at *
  simp only [returnData, callDispatcher, txStateWith, rangeCode, selFrozen]
  yul_exec [h1, mod_word hw1, shr_mod_word hw1, shr_and_frozen, bits_mod_8]
  rw [evmReturn_H_return, mstore_memory _ _ _ (by rw [free_pointer_memory _ rfl, size_three_words]; decide),
    free_pointer_memory _ rfl]
  exact readWithPadding_append _ _ 128 (by simp [ByteArray.size_append, size_toByteArray, size_zeroesNat])
    (size_toByteArray _)

#assert_proved dispatcherFrozenGetter

/-! ## The getters change nothing and are not payable -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `low()` with `msg.value = 0` leaves the storage as it was. -/
theorem dispatcherLowGetterKeeps (σ : Storage) (caller : AccountAddress) :
    storageAfter (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selLow []))) = some σ := by
  simp only [storageAfter, callDispatcher, txStateWith, rangeCode, selLow]
  yul_exec

#assert_proved dispatcherLowGetterKeeps

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `low()` is not payable: any `msg.value ≠ 0` reverts. -/
theorem dispatcherLowGetterValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith rangeCode σ caller value (calldataOf selLow []))) = true := by
  simp only [callReverted, callDispatcher, txStateWith, rangeCode, selLow]
  yul_exec [hv]

#assert_proved dispatcherLowGetterValueReverts

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `high()` with `msg.value = 0` leaves the storage as it was. -/
theorem dispatcherHighGetterKeeps (σ : Storage) (caller : AccountAddress) :
    storageAfter (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selHigh []))) = some σ := by
  simp only [storageAfter, callDispatcher, txStateWith, rangeCode, selHigh]
  yul_exec

#assert_proved dispatcherHighGetterKeeps

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `high()` is not payable: any `msg.value ≠ 0` reverts. -/
theorem dispatcherHighGetterValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith rangeCode σ caller value (calldataOf selHigh []))) = true := by
  simp only [callReverted, callDispatcher, txStateWith, rangeCode, selHigh]
  yul_exec [hv]

#assert_proved dispatcherHighGetterValueReverts

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `keeper()` with `msg.value = 0` leaves the storage as it was. -/
theorem dispatcherKeeperGetterKeeps (σ : Storage) (caller : AccountAddress) :
    storageAfter (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selKeeper []))) = some σ := by
  simp only [storageAfter, callDispatcher, txStateWith, rangeCode, selKeeper]
  yul_exec

#assert_proved dispatcherKeeperGetterKeeps

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `keeper()` is not payable: any `msg.value ≠ 0` reverts. -/
theorem dispatcherKeeperGetterValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith rangeCode σ caller value (calldataOf selKeeper []))) = true := by
  simp only [callReverted, callDispatcher, txStateWith, rangeCode, selKeeper]
  yul_exec [hv]

#assert_proved dispatcherKeeperGetterValueReverts

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `frozen()` with `msg.value = 0` leaves the storage as it was. -/
theorem dispatcherFrozenGetterKeeps (σ : Storage) (caller : AccountAddress) :
    storageAfter (callDispatcher 100 .none
      (txStateWith rangeCode σ caller ⟨0⟩ (calldataOf selFrozen []))) = some σ := by
  simp only [storageAfter, callDispatcher, txStateWith, rangeCode, selFrozen]
  yul_exec

#assert_proved dispatcherFrozenGetterKeeps

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `frozen()` is not payable: any `msg.value ≠ 0` reverts. -/
theorem dispatcherFrozenGetterValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith rangeCode σ caller value (calldataOf selFrozen []))) = true := by
  simp only [callReverted, callDispatcher, txStateWith, rangeCode, selFrozen]
  yul_exec [hv]

#assert_proved dispatcherFrozenGetterValueReverts

end RatsolTest.Range
