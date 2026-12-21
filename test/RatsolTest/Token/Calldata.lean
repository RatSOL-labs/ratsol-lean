import RatsolTest.Token.Code
import Ratsol

/-!
# Token example: calldata without a known selector

Token has no `receive` or `fallback`, so a call that does not select one of its three functions
reverts, for any storage, caller, `msg.value` and calldata bytes:

- `dispatcherShortCalldataReverts`: calldata shorter than 4 bytes;
- `dispatcherUnknownSelectorReverts`: a selector other than `transfer`, `balanceOf` and
  `totalSupply`.
-/

namespace RatsolTest.Token

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Calldata shorter than 4 bytes has no selector: the call reverts. -/
theorem dispatcherShortCalldataReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (cd : ByteArray) (h : cd.size < 4) :
    callReverted (callDispatcher 100 .none (txStateWith tokenCode σ caller value cd)) = true := by
  have hmod : cd.size % 2 ^ 256 = cd.size := Nat.mod_eq_of_lt (by omega)
  have hgt : (3 < cd.size) = False := eq_false (by omega)
  simp only [Nat.reducePow] at hmod
  simp only [callReverted, callDispatcher, txStateWith, tokenCode]
  yul_exec [hmod, hgt]

#assert_proved dispatcherShortCalldataReverts

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- A selector that is none of Token's three functions reverts. -/
theorem dispatcherUnknownSelectorReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (cd : ByteArray) (h4 : 4 ≤ cd.size)
    (h1 : selectorOf cd ≠ selTransfer) (h2 : selectorOf cd ≠ selBalanceOf)
    (h3 : selectorOf cd ≠ selTotalSupply) :
    callReverted (callDispatcher 100 .none (txStateWith tokenCode σ caller value cd)) = true := by
  have hsm : selectorOf cd % 2 ^ 256 = selectorOf cd :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (selectorOf_lt cd) (by decide))
  have h1' : (selTransfer = selectorOf cd) = False := eq_false (Ne.symm h1)
  have h2' : (selBalanceOf = selectorOf cd) = False := eq_false (Ne.symm h2)
  have h3' : (selTotalSupply = selectorOf cd) = False := eq_false (Ne.symm h3)
  simp only [selTransfer, selBalanceOf, selTotalSupply] at h1' h2' h3'
  simp only [Nat.reducePow] at hsm
  simp only [callReverted, callDispatcher, txStateWith, tokenCode]
  yul_exec [selector_eq cd h4, hsm, h1', h2', h3', List.find?_cons, List.find?_nil]

#assert_proved dispatcherUnknownSelectorReverts

end RatsolTest.Token
