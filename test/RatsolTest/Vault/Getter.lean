import RatsolTest.Vault.Withdraw

/-!
# Vault example: the getter `balances(address)`

`dispatcherBalancesGetter`: for any caller and any clean address `n`, the getter with
`msg.value = 0` returns exactly the 32-byte word stored at `mappingSlot 0 n`. So the slot the
withdraw theorems call `balanceOf` is the one the contract itself reports as `balances[n]`, not only
a slot computed in Lean. It is the kind of getter lemma that, once Ratsol generates one for each
compilation, takes a public variable's storage layout out of the trusted base; here its statement is
written by hand.

The return data goes through memory: three words after the slot computation, then the result
written at `0x80`, past their end, and returned from there. The theorem is proved by symbolic
execution alone (`vc_prove`), which follows memory with the lemmas of `Ratsol.VC.Memory`.

The getter also leaves the storage as it was (`dispatcherBalancesGetterKeeps`) and reverts for any
`msg.value ≠ 0` (`dispatcherBalancesGetterValueReverts`), both proved by `vc_prove` too.
-/

namespace RatsolTest.Vault

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout

/-- `balances(n)` returns the word at `balances[n]`'s slot, ABI-encoded as 32 bytes. -/
theorem dispatcherBalancesGetter (σ : Storage) (caller : AccountAddress) (n : Nat) (hn : n < 2 ^ 160) :
    returnData (callDispatcher 100 .none
      (txStateWith vaultCode σ caller ⟨0⟩ (calldataOf selBalances [n])))
      = some ((σ.find? (mappingSlot (.ofNat 0) (.ofNat n))).getD (.ofNat 0)).toByteArray := by
  vc_prove

#assert_proved dispatcherBalancesGetter

/-! ## The getters change nothing and are not payable -/

/-- `balances(n)` with `msg.value = 0` leaves the storage as it was. -/
theorem dispatcherBalancesGetterKeeps (σ : Storage) (caller : AccountAddress) (n : Nat) (hn : n < 2 ^ 160) :
    storageAfter (callDispatcher 100 .none
      (txStateWith vaultCode σ caller ⟨0⟩ (calldataOf selBalances [n]))) = some σ := by
  vc_prove

#assert_proved dispatcherBalancesGetterKeeps

/-- `balances(n)` is not payable: any `msg.value ≠ 0` reverts, whatever the argument. -/
theorem dispatcherBalancesGetterValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256) (n : Nat)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith vaultCode σ caller value (calldataOf selBalances [n]))) = true := by
  vc_prove

#assert_proved dispatcherBalancesGetterValueReverts

end RatsolTest.Vault
