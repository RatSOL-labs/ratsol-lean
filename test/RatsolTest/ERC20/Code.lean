import Ratsol.Tactic.KernelRfl
import Ratsol.Yul.Elab

/-!
# ERC20 example: Yul code

Runtime Yul (`irOptimized`) of `src/ERC20.sol` and its mutants `ERC20KeepsAllowance`,
`ERC20UncheckedAllowance` and `ERC20SilentTransferFrom` (`src/mutants/`) in ratsol-examples, produced by `solc` 0.8.39 with the
settings in that repository's `foundry.toml`, read from snapshots of that output by the Yul parser.

Storage: slot 0 is the mapping `balanceOf`, slot 1 the nested mapping `allowance`, slot 2 holds
`totalSupply`.
-/

namespace RatsolTest.ERC20

open EvmYul.Yul.Ast Ratsol.Yul

/-- `solc`'s `irOptimized` output for `src/ERC20.sol` in ratsol-examples. -/
def erc20Yul : String := include_str "ERC20.yul"
def erc20Code : YulContract := yul_runtime% erc20Yul
theorem erc20Code_read : readRuntime erc20Yul = .ok erc20Code := by kernel_rfl

/-- The mutant whose `transferFrom` does not lower the allowance. -/
def erc20KeepsAllowanceYul : String := include_str "ERC20KeepsAllowance.yul"
def erc20KeepsAllowanceCode : YulContract := yul_runtime% erc20KeepsAllowanceYul
theorem erc20KeepsAllowanceCode_read :
    readRuntime erc20KeepsAllowanceYul = .ok erc20KeepsAllowanceCode := by kernel_rfl

/-- The mutant whose `transferFrom` does not check the allowance, so that lowering it wraps around. -/
def erc20UncheckedAllowanceYul : String := include_str "ERC20UncheckedAllowance.yul"
def erc20UncheckedAllowanceCode : YulContract := yul_runtime% erc20UncheckedAllowanceYul
theorem erc20UncheckedAllowanceCode_read :
    readRuntime erc20UncheckedAllowanceYul = .ok erc20UncheckedAllowanceCode := by kernel_rfl

/-- The mutant whose `transferFrom` does not emit `Transfer`. -/
def erc20SilentTransferFromYul : String := include_str "ERC20SilentTransferFrom.yul"
def erc20SilentTransferFromCode : YulContract := yul_runtime% erc20SilentTransferFromYul
theorem erc20SilentTransferFromCode_read :
    readRuntime erc20SilentTransferFromYul = .ok erc20SilentTransferFromCode := by kernel_rfl

end RatsolTest.ERC20
