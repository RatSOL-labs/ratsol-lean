import Ratsol.Tactic.KernelRfl
import Ratsol.Yul.Elab

/-!
# Contracts with an `emits` clause for each function

`Emits.sol` emits an event only under a condition, events whose arguments' words are not the arguments
themselves (`intN`, `bytesN`), an event without arguments, and one about the returned value.
`EmitsBuggy.sol` gets one thing wrong in each function: an event is missing, has a wrong argument, is
emitted twice, is emitted when its condition does not hold, or is not in the specification.

The code is read from snapshots of `solc`'s `irOptimized` output, which `scripts/check_test_yul.py`
compares with the compiler.
-/

namespace RatsolTest.Emits

open EvmYul.Yul.Ast Ratsol.Yul

def emitsYul : String := include_str "Emits.yul"
def emitsCode : YulContract := yul_runtime% emitsYul
theorem emitsCode_read : readRuntime emitsYul = .ok emitsCode := by kernel_rfl

def emitsBuggyYul : String := include_str "EmitsBuggy.yul"
def emitsBuggyCode : YulContract := yul_runtime% emitsBuggyYul
theorem emitsBuggyCode_read : readRuntime emitsBuggyYul = .ok emitsBuggyCode := by kernel_rfl

end RatsolTest.Emits
