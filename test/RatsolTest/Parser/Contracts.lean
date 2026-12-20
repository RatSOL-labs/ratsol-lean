import Ratsol.Yul.Lower
import Ratsol.Tactic.KernelRfl
import RatsolTest.Owner.Code
import RatsolTest.Receiver.Code
import RatsolTest.Vault.Code

/-!
# The parser reads `solc`'s output as the examples' Lean code

For each example contract, the Lean code the proofs run on (`ownerCode`, ...) is exactly what
`readRuntime` makes of `solc`'s `irOptimized` output: the theorems below are checked by the kernel
evaluating the parser on the snapshot. `scripts/check_yul.py` checks that the snapshots (`*.yul`
next to each `Code.lean`) are `solc`'s current output.
-/

namespace RatsolTest.Parser.Contracts

open Ratsol.Yul

def ownerYul : String := include_str "../Owner/Owner.yul"
def ownerBuggyYul : String := include_str "../Owner/OwnerBuggy.yul"
def receiverYul : String := include_str "../Receiver/Receiver.yul"
def receiverBuggyYul : String := include_str "../Receiver/ReceiverBuggy.yul"
def vaultYul : String := include_str "../Vault/Vault.yul"
def vaultBuggyYul : String := include_str "../Vault/VaultBuggy.yul"

theorem ownerParsed : readRuntime ownerYul = .ok RatsolTest.Owner.ownerCode := by kernel_rfl
theorem ownerBuggyParsed : readRuntime ownerBuggyYul = .ok RatsolTest.Owner.ownerBuggyCode := by
  kernel_rfl
theorem receiverParsed : readRuntime receiverYul = .ok RatsolTest.Receiver.receiverCode := by
  kernel_rfl
theorem receiverBuggyParsed :
    readRuntime receiverBuggyYul = .ok RatsolTest.Receiver.receiverBuggyCode := by kernel_rfl
theorem vaultParsed : readRuntime vaultYul = .ok RatsolTest.Vault.vaultCode := by kernel_rfl
theorem vaultBuggyParsed : readRuntime vaultBuggyYul = .ok RatsolTest.Vault.vaultBuggyCode := by
  kernel_rfl

end RatsolTest.Parser.Contracts
