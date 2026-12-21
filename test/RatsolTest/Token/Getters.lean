import RatsolTest.Token.Transfer

/-!
# Token example: the getters

With `msg.value = 0` and for any caller, each public getter returns exactly the word in its slot,
ABI-encoded as 32 bytes:

- `dispatcherBalanceOfGetter`: `balanceOf(n)`, for a clean address `n`, returns the word at
  `mappingSlot 0 n`, the slot the `transfer` theorems call `balSlot n`;
- `dispatcherTotalSupplyGetter`: `totalSupply()` returns slot 1.

So the slots the `transfer` theorems talk about are the ones the contract itself reports.
`balanceOf(n)` writes its result at the free memory pointer, which it reads with `mload(64)` after
computing the slot (`return_word_at_free_pointer`); `totalSupply()` writes at `128` directly.
-/

namespace RatsolTest.Token

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `balanceOf(n)` returns the word at `balanceOf[n]`'s slot, ABI-encoded as 32 bytes. -/
theorem dispatcherBalanceOfGetter (σ : Storage) (caller : AccountAddress) (n : Nat) (hn : n < 2 ^ 160) :
    returnData (callDispatcher 100 .none
      (txStateWith tokenCode σ caller ⟨0⟩ (calldataOf selBalanceOf [n])))
      = some ((σ.find? (mappingSlot (.ofNat 0) (.ofNat n))).getD (.ofNat 0)).toByteArray := by
  have h256 : n % 2 ^ 256 = n := Nat.mod_eq_of_lt (by omega)
  have h160 : n % 2 ^ 160 = n := Nat.mod_eq_of_lt hn
  have hm := and_addr_mod
  simp only [Nat.reducePow] at h256 h160 hm
  simp only [returnData, callDispatcher, txStateWith, tokenCode, selBalanceOf]
  mapping_exec [h256, h160, hm, and_addr_of_lt n hn]
  rw [return_word_at_free_pointer _ (.ofNat n) (.ofNat 0) 128 (by norm_num) (by norm_num)
    (by simp only [keccak256_memory, mstore_memory_eq, toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      write_empty_64, write_words_0, write_words_32])
    (by simp only [keccak256_activeWords, mstore_activeWords, toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      MachineState.M]; rfl)]

#assert_proved dispatcherBalanceOfGetter

/-- Memory after the free memory pointer is set, as every call starts. -/
private theorem free_pointer_memory (ms : MachineState) (h : ms.memory = .mk #[]) :
    (ms.mstore (.ofNat 64) (.ofNat 128)).memory
      = (UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 128).toByteArray := by
  rw [mstore_memory_eq, h]; exact write_empty_64 _

private theorem size_96 (a b c : UInt256) : (a.toByteArray ++ b.toByteArray ++ c.toByteArray).size = 96 := by
  simp [ByteArray.size_append, size_toByteArray]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `totalSupply()` returns the word in slot 1, ABI-encoded as 32 bytes. -/
theorem dispatcherTotalSupplyGetter (σ : Storage) (caller : AccountAddress) :
    returnData (callDispatcher 100 .none
      (txStateWith tokenCode σ caller ⟨0⟩ (calldataOf selTotalSupply [])))
      = some ((σ.find? (.ofNat 1)).getD (.ofNat 0)).toByteArray := by
  simp only [returnData, callDispatcher, txStateWith, tokenCode, selTotalSupply]
  yul_exec
  rw [evmReturn_H_return, mstore_memory _ _ _ (by rw [free_pointer_memory _ rfl, size_96]; decide),
    free_pointer_memory _ rfl]
  exact readWithPadding_append _ _ 128 (by simp [ByteArray.size_append, size_toByteArray, size_zeroesNat])
    (size_toByteArray _)

#assert_proved dispatcherTotalSupplyGetter

end RatsolTest.Token
