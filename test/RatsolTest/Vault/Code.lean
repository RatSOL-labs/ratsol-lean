import Ratsol.Yul.Elab
import Ratsol.Tactic.KernelRfl
import Ratsol.Yul.Harness
import RatsolTest.Addresses

/-!
# Vault example: Yul code

Runtime Yul (`irOptimized`) of `src/Vault.sol` and its mutants `src/mutants/VaultBuggy.sol` and
`src/mutants/VaultUncheckedDeposit.sol` in ratsol-examples, produced by `solc` 0.8.39 with the
settings in that repository's `foundry.toml`, read from snapshots of that output (`Vault.yul`,
`VaultBuggy.yul`, `VaultUncheckedDeposit.yul`) by the Yul parser, like the Owner example.

`balances` is a `mapping(address => uint256)` at slot 0. `solc` computes the slot of `balances[a]` as
`mstore(0, a)`, `mstore(32, 0)`, `keccak256(0, 64)`: the hash of `a` and the mapping's slot, each as a
32-byte word.

The transaction harness (`txStateWith`, `contractAddr`) is `Ratsol.Yul.Harness`.
-/

namespace RatsolTest.Vault

open EvmYul EvmYul.Yul EvmYul.Yul.Ast

/-- `solc`'s `irOptimized` output for `src/Vault.sol` in ratsol-examples. -/
def vaultYul : String := include_str "Vault.yul"

/-- Runtime object `Vault_42_deployed`. -/
def vaultCode : YulContract := yul_runtime% vaultYul

theorem vaultCode_read : Ratsol.Yul.readRuntime vaultYul = .ok vaultCode := by kernel_rfl

/-- `solc`'s `irOptimized` output for `src/mutants/VaultBuggy.sol` in ratsol-examples. -/
def vaultBuggyYul : String := include_str "VaultBuggy.yul"

/-- Runtime object `VaultBuggy_32_deployed`: the mutant without the balance check. -/
def vaultBuggyCode : YulContract := yul_runtime% vaultBuggyYul

theorem vaultBuggyCode_read : Ratsol.Yul.readRuntime vaultBuggyYul = .ok vaultBuggyCode := by kernel_rfl

/-- `solc`'s `irOptimized` output for `src/mutants/VaultUncheckedDeposit.sol` in ratsol-examples. -/
def vaultUncheckedDepositYul : String := include_str "VaultUncheckedDeposit.yul"

/-- Runtime object `VaultUncheckedDeposit_42_deployed`: the mutant whose deposit is unchecked. -/
def vaultUncheckedDepositCode : YulContract := yul_runtime% vaultUncheckedDepositYul

theorem vaultUncheckedDepositCode_read :
    Ratsol.Yul.readRuntime vaultUncheckedDepositYul = .ok vaultUncheckedDepositCode := by kernel_rfl

def selBalances : Nat := 0x27e235e3
def selWithdraw : Nat := 0x2e1a7d4d
def selDeposit : Nat := 0xd0e30db0

end RatsolTest.Vault
