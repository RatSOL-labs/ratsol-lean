import Ratsol.Yul.Elab
import Ratsol.Solc.Bytecode
import Ratsol.Tactic.KernelRfl
import Ratsol.Yul.Harness
import RatsolTest.Addresses
import RatsolTest.Vault.Interface

/-!
# Vault example: Yul code

Runtime Yul (`irOptimized`) of `src/Vault.sol` and its mutants `src/mutants/VaultBuggy.sol` and
`src/mutants/VaultUncheckedDeposit.sol` in ratsol-examples, produced by `solc` 0.8.39 with the
settings in that repository's `foundry.toml`, read from snapshots of that output (`Vault.yul`,
`VaultBuggy.yul`, `VaultUncheckedDeposit.yul`) by the Yul parser, like the Owner example. Vault's
creation code comes from the same snapshot, and its creation and runtime bytecode from `solc`'s
standard JSON output for the same compilation (`Vault.json`).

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

/-- Creation code of object `Vault_42`: no constructor, only the check that no value is sent, then
    the runtime object returned. -/
def vaultCreation : YulContract := yul_creation% vaultYul

theorem vaultCreation_read : Ratsol.Yul.readCreation vaultYul = .ok vaultCreation := by kernel_rfl

/-- `solc`'s standard JSON output for the same compilation, with its creation and runtime bytecode. -/
def vaultJson : String := include_str "Vault.json"

/-- The creation bytecode `solc` gave `Vault`. -/
def vaultCreationBytes : ByteArray := solc_bytecode% vaultJson "Vault" "bytecode"

/-- The runtime bytecode `solc` gave `Vault`. -/
def vaultRuntimeBytes : ByteArray := solc_bytecode% vaultJson "Vault" "deployedBytecode"

#guard (Ratsol.Solc.solcBytecode vaultJson "Vault" "bytecode").toOption == some vaultCreationBytes
#guard (Ratsol.Solc.solcBytecode vaultJson "Vault" "deployedBytecode").toOption == some vaultRuntimeBytes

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

end RatsolTest.Vault
