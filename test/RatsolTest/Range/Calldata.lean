import RatsolTest.Range.Code
import Ratsol

/-!
# Range example: calldata without a known selector

Range has no `receive` or `fallback`, so a call that does not select one of its six functions
reverts, for any storage, caller, `msg.value` and calldata bytes:

- `dispatcherShortCalldataReverts`: calldata shorter than 4 bytes;
- `dispatcherUnknownSelectorReverts`: a selector other than `include`, `setFrozen`, `low`, `high`,
  `keeper` and `frozen`.
-/

namespace RatsolTest.Range

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Calldata shorter than 4 bytes has no selector: the call reverts. -/
theorem dispatcherShortCalldataReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (cd : ByteArray) (h : cd.size < 4) :
    callReverted (callDispatcher 100 .none (txStateWith rangeCode σ caller value cd)) = true := by
  have hmod : cd.size % 2 ^ 256 = cd.size := Nat.mod_eq_of_lt (by omega)
  have hgt : (3 < cd.size) = False := eq_false (by omega)
  simp only [Nat.reducePow] at hmod
  simp only [callReverted, callDispatcher, txStateWith, rangeCode]
  yul_exec [hmod, hgt]

#assert_proved dispatcherShortCalldataReverts

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- A selector that is none of Range's six functions reverts. -/
theorem dispatcherUnknownSelectorReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (cd : ByteArray) (h4 : 4 ≤ cd.size)
    (h1 : selectorOf cd ≠ selInclude) (h2 : selectorOf cd ≠ selSetFrozen) (h3 : selectorOf cd ≠ selLow)
    (h5 : selectorOf cd ≠ selHigh) (h6 : selectorOf cd ≠ selKeeper) (h7 : selectorOf cd ≠ selFrozen) :
    callReverted (callDispatcher 100 .none (txStateWith rangeCode σ caller value cd)) = true := by
  have hsm : selectorOf cd % 2 ^ 256 = selectorOf cd :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (selectorOf_lt cd) (by decide))
  have h1' : (selInclude = selectorOf cd) = False := eq_false (Ne.symm h1)
  have h2' : (selSetFrozen = selectorOf cd) = False := eq_false (Ne.symm h2)
  have h3' : (selLow = selectorOf cd) = False := eq_false (Ne.symm h3)
  have h5' : (selHigh = selectorOf cd) = False := eq_false (Ne.symm h5)
  have h6' : (selKeeper = selectorOf cd) = False := eq_false (Ne.symm h6)
  have h7' : (selFrozen = selectorOf cd) = False := eq_false (Ne.symm h7)
  simp only [selInclude, selSetFrozen, selLow, selHigh, selKeeper, selFrozen] at h1' h2' h3' h5' h6' h7'
  simp only [Nat.reducePow] at hsm
  simp only [callReverted, callDispatcher, txStateWith, rangeCode]
  yul_exec [selector_eq cd h4, hsm, h1', h2', h3', h5', h6', h7', List.find?_cons, List.find?_nil]

#assert_proved dispatcherUnknownSelectorReverts

end RatsolTest.Range
