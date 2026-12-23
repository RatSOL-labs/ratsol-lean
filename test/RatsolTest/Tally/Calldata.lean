import RatsolTest.Tally.Code
import Ratsol

/-!
# Tally example: calldata without a known selector

Tally has no `receive` or `fallback`, so a call that does not select one of its four functions
reverts, for any storage, caller, `msg.value` and calldata bytes:

- `dispatcherShortCalldataReverts`: calldata shorter than 4 bytes;
- `dispatcherUnknownSelectorReverts`: a selector other than `counts`, `add`, `total` and `cap`.

Both are proved by symbolic execution alone (`vc_prove`), with the calldata symbolic.
-/

namespace RatsolTest.Tally

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout

/-- Calldata shorter than 4 bytes has no selector: the call reverts. -/
theorem dispatcherShortCalldataReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (cd : ByteArray) (h : cd.size < 4) :
    callReverted (callDispatcher 100 .none (txStateWith tallyCode σ caller value cd)) = true := by
  vc_prove

#assert_proved dispatcherShortCalldataReverts

/-- A selector that is none of Tally's four functions reverts. -/
theorem dispatcherUnknownSelectorReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (cd : ByteArray) (h4 : 4 ≤ cd.size)
    (h1 : selectorOf cd ≠ selCounts) (h2 : selectorOf cd ≠ selAdd) (h3 : selectorOf cd ≠ selTotal)
    (h5 : selectorOf cd ≠ selCap) :
    callReverted (callDispatcher 100 .none (txStateWith tallyCode σ caller value cd)) = true := by
  vc_prove

#assert_proved dispatcherUnknownSelectorReverts

end RatsolTest.Tally
