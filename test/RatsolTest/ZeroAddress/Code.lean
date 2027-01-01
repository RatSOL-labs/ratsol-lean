import Ratsol.Tactic.KernelRfl
import Ratsol.Yul.Elab

/-!
# Contracts that compare addresses with `address(0)`

`ZeroAddress.sol` rejects the zero address as an argument, emits it in an event, stores it and reads a
mapping at it. `ZeroAddressBuggy.sol` gets one thing wrong in each of these functions.

The code is read from snapshots of `solc`'s `irOptimized` output, which `scripts/check_test_yul.py`
compares with the compiler.
-/

namespace RatsolTest.ZeroAddress

open EvmYul.Yul.Ast Ratsol.Yul

def zeroAddressYul : String := include_str "ZeroAddress.yul"
def zeroAddressCode : YulContract := yul_runtime% zeroAddressYul
theorem zeroAddressCode_read : readRuntime zeroAddressYul = .ok zeroAddressCode := by kernel_rfl

def zeroAddressBuggyYul : String := include_str "ZeroAddressBuggy.yul"
def zeroAddressBuggyCode : YulContract := yul_runtime% zeroAddressBuggyYul
theorem zeroAddressBuggyCode_read : readRuntime zeroAddressBuggyYul = .ok zeroAddressBuggyCode := by
  kernel_rfl

end RatsolTest.ZeroAddress
