import Ratsol.Yul.Elab
import Ratsol.Solc.Bytecode
import Ratsol.Tactic.KernelRfl
import Ratsol.Yul.Harness
import RatsolTest.Addresses
import RatsolTest.Tally.Interface

/-!
# Tally example: Yul code

Runtime Yul (`irOptimized`) of `src/Tally.sol` and its mutant `src/mutants/TallyBuggy.sol` in
ratsol-examples, produced by `solc` 0.8.39 with the settings in that repository's `foundry.toml`,
read from snapshots of that output (`Tally.yul`, `TallyBuggy.yul`) by the Yul parser.

Storage: `counts`, a `mapping(address => uint256)`, at slot 0; `total` at slot 1; `cap` at slot 2.

Unlike the other examples, the runtime code has Yul functions besides the dispatcher:

- `fun_min(var_a, var_b) -> var`, from Solidity's `_min`: `if lt(var_a, var_b) { var := var_a leave }`
  then `var := var_b`;
- `checked_add_uint256(x, y) -> sum`: `sum := add(x, y)`, and `solc`'s panic with code `0x11` if
  `gt(x, sum)`; `add(x)` calls it twice, for the count and for the total.

`_credit` is inlined into `add`.
-/

namespace RatsolTest.Tally

open EvmYul EvmYul.Yul EvmYul.Yul.Ast

/-- `solc`'s `irOptimized` output for `src/Tally.sol` in ratsol-examples. -/
def tallyYul : String := include_str "Tally.yul"

/-- Runtime object `Tally_72_deployed`. -/
def tallyCode : YulContract := yul_runtime% tallyYul

theorem tallyCode_read : Ratsol.Yul.readRuntime tallyYul = .ok tallyCode := by kernel_rfl

/-- Creation code of object `Tally_72`: the constructor, then the runtime object returned. -/
def tallyCreation : YulContract := yul_creation% tallyYul

theorem tallyCreation_read : Ratsol.Yul.readCreation tallyYul = .ok tallyCreation := by kernel_rfl

/-- `solc`'s standard JSON output for the same compilation, with its creation and runtime bytecode. -/
def tallyJson : String := include_str "Tally.json"

/-- The creation bytecode `solc` gave `Tally`. -/
def tallyCreationBytes : ByteArray := solc_bytecode% tallyJson "Tally" "bytecode"

/-- The runtime bytecode `solc` gave `Tally`. -/
def tallyRuntimeBytes : ByteArray := solc_bytecode% tallyJson "Tally" "deployedBytecode"

#guard (Ratsol.Solc.solcBytecode tallyJson "Tally" "bytecode").toOption == some tallyCreationBytes
#guard (Ratsol.Solc.solcBytecode tallyJson "Tally" "deployedBytecode").toOption == some tallyRuntimeBytes

/-- `solc`'s `irOptimized` output for `src/mutants/TallyBuggy.sol` in ratsol-examples. -/
def tallyBuggyYul : String := include_str "TallyBuggy.yul"

/-- Runtime object `TallyBuggy_71_deployed`: the mutant whose `_min` returns the larger value. -/
def tallyBuggyCode : YulContract := yul_runtime% tallyBuggyYul

theorem tallyBuggyCode_read : Ratsol.Yul.readRuntime tallyBuggyYul = .ok tallyBuggyCode := by kernel_rfl

end RatsolTest.Tally
