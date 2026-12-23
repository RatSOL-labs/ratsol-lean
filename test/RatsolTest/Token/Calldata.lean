import RatsolTest.Token.Code
import Ratsol

/-!
# Token example: calldata without a known selector

Token has no `receive` or `fallback`, so a call that does not select one of its three functions
reverts, for any storage, caller, `msg.value` and calldata bytes:

- `dispatcherShortCalldataReverts`: calldata shorter than 4 bytes;
- `dispatcherUnknownSelectorReverts`: a selector other than `transfer`, `balanceOf` and
  `totalSupply`.

Both are proved by symbolic execution alone (`vc_prove`), with the calldata symbolic.
-/

namespace RatsolTest.Token

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout

/-- Calldata shorter than 4 bytes has no selector: the call reverts. -/
theorem dispatcherShortCalldataReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (cd : ByteArray) (h : cd.size < 4) :
    callReverted (callDispatcher 100 .none (txStateWith tokenCode σ caller value cd)) = true := by
  vc_prove

#assert_proved dispatcherShortCalldataReverts

/-- A selector that is none of Token's three functions reverts. -/
theorem dispatcherUnknownSelectorReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (cd : ByteArray) (h4 : 4 ≤ cd.size)
    (h1 : selectorOf cd ≠ selTransfer) (h2 : selectorOf cd ≠ selBalanceOf)
    (h3 : selectorOf cd ≠ selTotalSupply) :
    callReverted (callDispatcher 100 .none (txStateWith tokenCode σ caller value cd)) = true := by
  vc_prove

#assert_proved dispatcherUnknownSelectorReverts

end RatsolTest.Token
