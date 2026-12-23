import RatsolTest.Range.Code
import Ratsol

/-!
# Range example: calldata without a known selector

Range has no `receive` or `fallback`, so a call that does not select one of its six functions
reverts, for any storage, caller, `msg.value` and calldata bytes:

- `dispatcherShortCalldataReverts`: calldata shorter than 4 bytes;
- `dispatcherUnknownSelectorReverts`: a selector other than `include`, `setFrozen`, `low`, `high`,
  `keeper` and `frozen`.

Both are proved by symbolic execution alone (`vc_prove`), with the calldata symbolic.
-/

namespace RatsolTest.Range

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul

/-- Calldata shorter than 4 bytes has no selector: the call reverts. -/
theorem dispatcherShortCalldataReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (cd : ByteArray) (h : cd.size < 4) :
    callReverted (callDispatcher 100 .none (txStateWith rangeCode σ caller value cd)) = true := by
  vc_prove

#assert_proved dispatcherShortCalldataReverts

/-- A selector that is none of Range's six functions reverts. -/
theorem dispatcherUnknownSelectorReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (cd : ByteArray) (h4 : 4 ≤ cd.size)
    (h1 : selectorOf cd ≠ selInclude) (h2 : selectorOf cd ≠ selSetFrozen) (h3 : selectorOf cd ≠ selLow)
    (h5 : selectorOf cd ≠ selHigh) (h6 : selectorOf cd ≠ selKeeper) (h7 : selectorOf cd ≠ selFrozen) :
    callReverted (callDispatcher 100 .none (txStateWith rangeCode σ caller value cd)) = true := by
  vc_prove

#assert_proved dispatcherUnknownSelectorReverts

end RatsolTest.Range
