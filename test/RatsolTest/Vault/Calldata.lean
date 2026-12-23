import RatsolTest.Vault.Withdraw

/-!
# Vault example: calldata without a known selector

Vault has no `receive` or `fallback`, so a call that does not select one of its three functions
reverts, for any storage, caller, `msg.value` and calldata bytes:

- `dispatcherShortCalldataReverts`: calldata shorter than 4 bytes;
- `dispatcherUnknownSelectorReverts`: a selector other than `balances`, `withdraw` and `deposit`.

Both are proved by symbolic execution alone (`vc_prove`), with the calldata symbolic.
-/

namespace RatsolTest.Vault

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul

/-- Calldata shorter than 4 bytes has no selector: the call reverts. -/
theorem dispatcherShortCalldataReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (cd : ByteArray) (h : cd.size < 4) :
    callReverted (callDispatcher 100 .none (txStateWith vaultCode σ caller value cd)) = true := by
  vc_prove

#assert_proved dispatcherShortCalldataReverts

/-- A selector that is none of Vault's three functions reverts. -/
theorem dispatcherUnknownSelectorReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (cd : ByteArray) (h4 : 4 ≤ cd.size)
    (h1 : selectorOf cd ≠ selBalances) (h2 : selectorOf cd ≠ selWithdraw)
    (h3 : selectorOf cd ≠ selDeposit) :
    callReverted (callDispatcher 100 .none (txStateWith vaultCode σ caller value cd)) = true := by
  vc_prove

#assert_proved dispatcherUnknownSelectorReverts

end RatsolTest.Vault
