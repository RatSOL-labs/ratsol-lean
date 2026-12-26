import Ratsol.Tactic.KernelRfl
import Ratsol.Yul.Elab

/-!
# A mapping inside a mapping

`Allowance.sol` keeps allowances, `mapping(address => mapping(address => uint256))`, next to balances.
`AllowanceBuggy.sol` is the same contract with two bugs: `approve` swaps the two keys, and
`transferFrom` does not lower the allowance.

The code is read from snapshots of `solc`'s `irOptimized` output, which `scripts/check_test_yul.py`
compares with the compiler.
-/

namespace RatsolTest.Allowance

open EvmYul.Yul.Ast Ratsol.Yul

def allowanceYul : String := include_str "Allowance.yul"
def allowanceCode : YulContract := yul_runtime% allowanceYul
theorem allowanceCode_read : readRuntime allowanceYul = .ok allowanceCode := by kernel_rfl

def allowanceBuggyYul : String := include_str "AllowanceBuggy.yul"
def allowanceBuggyCode : YulContract := yul_runtime% allowanceBuggyYul
theorem allowanceBuggyCode_read : readRuntime allowanceBuggyYul = .ok allowanceBuggyCode := by
  kernel_rfl

end RatsolTest.Allowance
