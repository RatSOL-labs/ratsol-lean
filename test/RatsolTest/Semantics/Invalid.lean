import Ratsol
import RatsolTest.Owner.Code

/-!
# `invalid` reverts the call

On the EVM `invalid` undoes everything the call did, as `revert(0, 0)` does. The semantics ends such a
call with an exception of its own, `InvalidInstruction`. These theorems pin that it counts as a revert
with empty revert data, whatever was written before it, and that running out of fuel does not.
-/

namespace RatsolTest.Semantics

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Yul

/-- A contract that writes to slot 0 and then runs `invalid`. -/
def storeThenInvalid : YulContract :=
  { dispatcher := <s { sstore(0, 1) invalid() } >, functions := ∅ }

theorem invalidReverts (σ : Storage) (caller : AccountAddress) (value : UInt256) :
    let r := callDispatcher 50 .none (txStateWith storeThenInvalid σ caller value .empty)
    callReverted r = true ∧ revertData r = some .empty ∧ storageAfter r = none := by
  simp only [callReverted, revertData, storageAfter, storeThenInvalid, txStateWith]
  yul_exec

#assert_proved invalidReverts

example : callReverted (.error .OutOfFuel) = false := rfl
example : revertData (.error .OutOfFuel) = none := rfl

end RatsolTest.Semantics
