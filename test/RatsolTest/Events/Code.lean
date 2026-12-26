import Ratsol.Tactic.KernelRfl
import Ratsol.Yul.Elab

/-!
# Contracts that emit events

`Events.sol` emits an event with each of `log0` to `log4`, with no data or with one or two
words of it, in the constructor and in its functions. In `transfer`, a revert with data, the slots of mapping entries and
the returned word all come after an event, whose data is still in memory. `EventsBuggy.sol` is the
same contract with a wrong `transfer`: the receiver's balance becomes the value instead of growing by
it.

The code is read from snapshots of `solc`'s `irOptimized` output, which `scripts/check_test_yul.py`
compares with the compiler.
-/

namespace RatsolTest.Events

open EvmYul.Yul.Ast Ratsol.Yul

def eventsYul : String := include_str "Events.yul"
def eventsCode : YulContract := yul_runtime% eventsYul
theorem eventsCode_read : readRuntime eventsYul = .ok eventsCode := by kernel_rfl

def eventsBuggyYul : String := include_str "EventsBuggy.yul"
def eventsBuggyCode : YulContract := yul_runtime% eventsBuggyYul
theorem eventsBuggyCode_read : readRuntime eventsBuggyYul = .ok eventsBuggyCode := by kernel_rfl

end RatsolTest.Events
