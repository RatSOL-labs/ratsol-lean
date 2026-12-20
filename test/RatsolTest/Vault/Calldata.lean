import RatsolTest.Vault.Withdraw

/-!
# Vault example: calldata without a known selector

Vault has no `receive` or `fallback`, so a call that does not select one of its three functions
reverts, for any storage, caller, `msg.value` and calldata bytes:

- `dispatcherShortCalldataReverts`: calldata shorter than 4 bytes;
- `dispatcherUnknownSelectorReverts`: a selector other than `balances`, `withdraw` and `deposit`.
-/

namespace RatsolTest.Vault

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul RatsolTest.Owner

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Calldata shorter than 4 bytes has no selector: the call reverts. -/
theorem dispatcherShortCalldataReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (cd : ByteArray) (h : cd.size < 4) :
    callReverted (callDispatcher 100 .none (txStateWith vaultCode σ caller value cd)) = true := by
  have hmod : cd.size % 2 ^ 256 = cd.size := Nat.mod_eq_of_lt (by omega)
  have hgt : (3 < cd.size) = False := eq_false (by omega)
  simp only [Nat.reducePow] at hmod
  simp only [callReverted, callDispatcher, txStateWith, vaultCode]
  yul_exec [hmod, hgt]

#assert_proved dispatcherShortCalldataReverts

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- A selector that is none of Vault's three functions reverts. -/
theorem dispatcherUnknownSelectorReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (cd : ByteArray) (h4 : 4 ≤ cd.size) (hs : cd.size < 2 ^ 256)
    (h1 : selectorOf cd ≠ selBalances) (h2 : selectorOf cd ≠ selWithdraw)
    (h3 : selectorOf cd ≠ selDeposit) :
    callReverted (callDispatcher 100 .none (txStateWith vaultCode σ caller value cd)) = true := by
  have hmod : cd.size % 2 ^ 256 = cd.size := Nat.mod_eq_of_lt hs
  have hgt : (3 < cd.size) = True := eq_true (by omega)
  have hsm : selectorOf cd % 2 ^ 256 = selectorOf cd :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (selectorOf_lt cd) (by decide))
  have h1' : (selBalances = selectorOf cd) = False := eq_false (Ne.symm h1)
  have h2' : (selWithdraw = selectorOf cd) = False := eq_false (Ne.symm h2)
  have h3' : (selDeposit = selectorOf cd) = False := eq_false (Ne.symm h3)
  simp only [selBalances, selWithdraw, selDeposit] at h1' h2' h3'
  simp only [Nat.reducePow] at hmod hsm
  simp only [callReverted, callDispatcher, txStateWith, vaultCode]
  yul_exec [hmod, hgt, selector_eq cd h4, hsm, h1', h2', h3', List.find?_cons, List.find?_nil]

#assert_proved dispatcherUnknownSelectorReverts

end RatsolTest.Vault
