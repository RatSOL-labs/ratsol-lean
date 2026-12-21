import RatsolTest.Tally.Code
import Ratsol

/-!
# Tally example: the getters

With `msg.value = 0` and for any caller, each public getter returns exactly the word in its slot,
ABI-encoded as 32 bytes:

- `dispatcherCountsGetter`: `counts(n)`, for a clean address `n`, returns the word at
  `mappingSlot 0 n`, the slot the `add` theorems call `countSlot n`;
- `dispatcherTotalGetter`: `total()` returns slot 1;
- `dispatcherCapGetter`: `cap()` returns slot 2.

So the slots the `add` theorems talk about are the ones the contract itself reports. `total()` and
`cap()` write their result at the free memory pointer, which they read with `mload(64)`:
`lookupMemory_free_pointer` gives the value the call's first statement stored there.

Each getter also leaves the storage as it was (`dispatcherCountsGetterKeeps`, ...) and reverts for
any `msg.value ≠ 0` (`dispatcherCountsGetterValueReverts`, ...).
-/

namespace RatsolTest.Tally

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `counts(n)` returns the word at `counts[n]`'s slot, ABI-encoded as 32 bytes. -/
theorem dispatcherCountsGetter (σ : Storage) (caller : AccountAddress) (n : Nat) (hn : n < 2 ^ 160) :
    returnData (callDispatcher 100 .none
      (txStateWith tallyCode σ caller ⟨0⟩ (calldataOf selCounts [n])))
      = some ((σ.find? (mappingSlot (.ofNat 0) (.ofNat n))).getD (.ofNat 0)).toByteArray := by
  have h256 : n % 2 ^ 256 = n := Nat.mod_eq_of_lt (by omega)
  have h160 : n % 2 ^ 160 = n := Nat.mod_eq_of_lt hn
  have hm := and_addr_mod
  simp only [Nat.reducePow] at h256 h160 hm
  simp only [returnData, callDispatcher, txStateWith, tallyCode, selCounts]
  mapping_exec [h256, h160, hm, and_addr_of_lt n hn]
  have h96 : ∀ a b c : UInt256, (a.toByteArray ++ b.toByteArray ++ c.toByteArray).size = 96 := by
    intro a b c; simp [ByteArray.size_append, size_toByteArray]
  rw [evmReturn_H_return, mstore_memory _ _ _ (by
    simp only [keccak256_memory, mstore_memory_eq, toNat_ofNat, Nat.reducePow, Nat.reduceMod, write_empty_64,
      write_words_0, write_words_32, h96]; decide)]
  simp only [keccak256_memory, mstore_memory_eq, toNat_ofNat, Nat.reducePow, Nat.reduceMod, write_empty_64,
    write_words_0, write_words_32, h96]
  exact readWithPadding_append _ _ 128 (by simp [ByteArray.size_append, size_toByteArray, size_zeroesNat])
    (size_toByteArray _)

#assert_proved dispatcherCountsGetter

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `total()` returns the word in slot 1, ABI-encoded as 32 bytes. -/
theorem dispatcherTotalGetter (σ : Storage) (caller : AccountAddress) :
    returnData (callDispatcher 100 .none
      (txStateWith tallyCode σ caller ⟨0⟩ (calldataOf selTotal [])))
      = some ((σ.find? (.ofNat 1)).getD (.ofNat 0)).toByteArray := by
  simp only [returnData, callDispatcher, txStateWith, tallyCode, selTotal]
  yul_exec [MachineState.mload, lookupMemory_free_pointer]
  rw [evmReturn_H_return, mstore_memory _ _ _ (by rw [free_pointer_memory _ rfl, size_three_words]; decide),
    free_pointer_memory _ rfl]
  exact readWithPadding_append _ _ 128 (by simp [ByteArray.size_append, size_toByteArray, size_zeroesNat])
    (size_toByteArray _)

#assert_proved dispatcherTotalGetter

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `cap()` returns the word in slot 2, ABI-encoded as 32 bytes. -/
theorem dispatcherCapGetter (σ : Storage) (caller : AccountAddress) :
    returnData (callDispatcher 100 .none
      (txStateWith tallyCode σ caller ⟨0⟩ (calldataOf selCap [])))
      = some ((σ.find? (.ofNat 2)).getD (.ofNat 0)).toByteArray := by
  simp only [returnData, callDispatcher, txStateWith, tallyCode, selCap]
  yul_exec [MachineState.mload, lookupMemory_free_pointer]
  rw [evmReturn_H_return, mstore_memory _ _ _ (by rw [free_pointer_memory _ rfl, size_three_words]; decide),
    free_pointer_memory _ rfl]
  exact readWithPadding_append _ _ 128 (by simp [ByteArray.size_append, size_toByteArray, size_zeroesNat])
    (size_toByteArray _)

#assert_proved dispatcherCapGetter

/-! ## The getters change nothing and are not payable -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `counts(n)` with `msg.value = 0` leaves the storage as it was. -/
theorem dispatcherCountsGetterKeeps (σ : Storage) (caller : AccountAddress) (n : Nat) (hn : n < 2 ^ 160) :
    storageAfter (callDispatcher 100 .none
      (txStateWith tallyCode σ caller ⟨0⟩ (calldataOf selCounts [n]))) = some σ := by
  have h256 : n % 2 ^ 256 = n := Nat.mod_eq_of_lt (by omega)
  have h160 : n % 2 ^ 160 = n := Nat.mod_eq_of_lt hn
  have hm := and_addr_mod
  simp only [Nat.reducePow] at h256 h160 hm
  simp only [storageAfter, callDispatcher, txStateWith, tallyCode, selCounts]
  mapping_exec [h256, h160, hm, and_addr_of_lt n hn]

#assert_proved dispatcherCountsGetterKeeps

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `counts(n)` is not payable: any `msg.value ≠ 0` reverts, whatever the argument. -/
theorem dispatcherCountsGetterValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256) (n : Nat)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith tallyCode σ caller value (calldataOf selCounts [n]))) = true := by
  simp only [callReverted, callDispatcher, txStateWith, tallyCode, selCounts]
  yul_exec [hv]

#assert_proved dispatcherCountsGetterValueReverts

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `total()` with `msg.value = 0` leaves the storage as it was. -/
theorem dispatcherTotalGetterKeeps (σ : Storage) (caller : AccountAddress) :
    storageAfter (callDispatcher 100 .none
      (txStateWith tallyCode σ caller ⟨0⟩ (calldataOf selTotal []))) = some σ := by
  simp only [storageAfter, callDispatcher, txStateWith, tallyCode, selTotal]
  yul_exec

#assert_proved dispatcherTotalGetterKeeps

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `total()` is not payable: any `msg.value ≠ 0` reverts. -/
theorem dispatcherTotalGetterValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith tallyCode σ caller value (calldataOf selTotal []))) = true := by
  simp only [callReverted, callDispatcher, txStateWith, tallyCode, selTotal]
  yul_exec [hv]

#assert_proved dispatcherTotalGetterValueReverts

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `cap()` with `msg.value = 0` leaves the storage as it was. -/
theorem dispatcherCapGetterKeeps (σ : Storage) (caller : AccountAddress) :
    storageAfter (callDispatcher 100 .none
      (txStateWith tallyCode σ caller ⟨0⟩ (calldataOf selCap []))) = some σ := by
  simp only [storageAfter, callDispatcher, txStateWith, tallyCode, selCap]
  yul_exec

#assert_proved dispatcherCapGetterKeeps

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `cap()` is not payable: any `msg.value ≠ 0` reverts. -/
theorem dispatcherCapGetterValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith tallyCode σ caller value (calldataOf selCap []))) = true := by
  simp only [callReverted, callDispatcher, txStateWith, tallyCode, selCap]
  yul_exec [hv]

#assert_proved dispatcherCapGetterValueReverts

end RatsolTest.Tally
