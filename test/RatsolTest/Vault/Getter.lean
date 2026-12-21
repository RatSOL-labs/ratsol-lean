import RatsolTest.Vault.Withdraw

/-!
# Vault example: the getter `balances(address)`

`dispatcherBalancesGetter`: for any caller and any clean address `n`, the getter with
`msg.value = 0` returns exactly the 32-byte word stored at `mappingSlot 0 n`. So the slot the
withdraw theorems call `balanceOf` is the one the contract itself reports as `balances[n]`, not only
a slot computed in Lean. It is the kind of getter lemma that, once Ratsol generates one for each
compilation, takes a public variable's storage layout out of the trusted base; here it is written by
hand for one contract.

The return data goes through memory: three words after the slot computation (`write_words_0`,
`write_words_32`), then the result written at `0x80`, past their end, and returned from there.

The getter also leaves the storage as it was (`dispatcherBalancesGetterKeeps`) and reverts for any
`msg.value ≠ 0` (`dispatcherBalancesGetterValueReverts`).
-/

namespace RatsolTest.Vault

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `balances(n)` returns the word at `balances[n]`'s slot, ABI-encoded as 32 bytes. -/
theorem dispatcherBalancesGetter (σ : Storage) (caller : AccountAddress) (n : Nat) (hn : n < 2 ^ 160) :
    returnData (callDispatcher 100 .none
      (txStateWith vaultCode σ caller ⟨0⟩ (calldataOf selBalances [n])))
      = some ((σ.find? (mappingSlot (.ofNat 0) (.ofNat n))).getD (.ofNat 0)).toByteArray := by
  have h256 : n % 2 ^ 256 = n := Nat.mod_eq_of_lt (by omega)
  have h160 : n % 2 ^ 160 = n := Nat.mod_eq_of_lt hn
  have hm := and_addr_mod
  simp only [Nat.reducePow] at h256 h160 hm
  simp only [returnData, callDispatcher, txStateWith, vaultCode, selBalances]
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

#assert_proved dispatcherBalancesGetter

/-! ## The getters change nothing and are not payable -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `balances(n)` with `msg.value = 0` leaves the storage as it was. -/
theorem dispatcherBalancesGetterKeeps (σ : Storage) (caller : AccountAddress) (n : Nat) (hn : n < 2 ^ 160) :
    storageAfter (callDispatcher 100 .none
      (txStateWith vaultCode σ caller ⟨0⟩ (calldataOf selBalances [n]))) = some σ := by
  have h256 : n % 2 ^ 256 = n := Nat.mod_eq_of_lt (by omega)
  have h160 : n % 2 ^ 160 = n := Nat.mod_eq_of_lt hn
  have hm := and_addr_mod
  simp only [Nat.reducePow] at h256 h160 hm
  simp only [storageAfter, callDispatcher, txStateWith, vaultCode, selBalances]
  mapping_exec [h256, h160, hm, and_addr_of_lt n hn]

#assert_proved dispatcherBalancesGetterKeeps

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `balances(n)` is not payable: any `msg.value ≠ 0` reverts, whatever the argument. -/
theorem dispatcherBalancesGetterValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256) (n : Nat)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith vaultCode σ caller value (calldataOf selBalances [n]))) = true := by
  simp only [callReverted, callDispatcher, txStateWith, vaultCode, selBalances]
  yul_exec [hv]

#assert_proved dispatcherBalancesGetterValueReverts

end RatsolTest.Vault
