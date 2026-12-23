import Ratsol.Yul.Elab
import Ratsol.Solc.Bytecode
import Ratsol.Tactic.KernelRfl
import Ratsol.Yul.Harness
import RatsolTest.Addresses
import RatsolTest.Range.Interface

/-!
# Range example: Yul code

Runtime Yul (`irOptimized`) of `src/Range.sol` and its mutant `src/mutants/RangeBuggy.sol` in
ratsol-examples, produced by `solc` 0.8.39 with the settings in that repository's `foundry.toml`,
read from snapshots of that output (`Range.yul`, `RangeBuggy.yul`) by the Yul parser.

Storage: slot 0 holds `low` (`uint128`, bits 0 to 127) and `high` (`uint128`, bits 128 to 255);
slot 1 holds `keeper` (`address`, bits 0 to 159) and `frozen` (`bool`, bits 160 to 167).

`include(x)` reverts with `Error("frozen")` if `frozen` is set. The `if/else` becomes a Yul `switch`
on `lt(x, low)`: `default` (x < low) writes `low`, `case 0` writes `high` if `gt(x, high)`. Each write
reads slot 0 and keeps the other half with a mask. `assert(low <= high)` reads slot 0 again and
reverts with `Panic(0x01)` if `gt(low, high)`, an inline copy of the panic block.

`setFrozen(f)` reverts with `Error("not keeper")` unless the caller is `keeper`, then writes the
`frozen` byte of slot 1 and keeps the address below it with a mask.

The mutant writes `high` in `case 0` without comparing `x` with `high`.
-/

namespace RatsolTest.Range

open EvmYul EvmYul.Yul EvmYul.Yul.Ast

/-- `solc`'s `irOptimized` output for `src/Range.sol` in ratsol-examples. -/
def rangeYul : String := include_str "Range.yul"

/-- Runtime object `Range_84_deployed`. -/
def rangeCode : YulContract := yul_runtime% rangeYul

theorem rangeCode_read : Ratsol.Yul.readRuntime rangeYul = .ok rangeCode := by kernel_rfl

/-- Creation code of object `Range_84`: the constructor, then the runtime object returned. -/
def rangeCreation : YulContract := yul_creation% rangeYul

theorem rangeCreation_read : Ratsol.Yul.readCreation rangeYul = .ok rangeCreation := by kernel_rfl

/-- `solc`'s standard JSON output for the same compilation, with its creation and runtime bytecode. -/
def rangeJson : String := include_str "Range.json"

/-- The creation bytecode `solc` gave `Range`. -/
def rangeCreationBytes : ByteArray := solc_bytecode% rangeJson "Range" "bytecode"

/-- The runtime bytecode `solc` gave `Range`. -/
def rangeRuntimeBytes : ByteArray := solc_bytecode% rangeJson "Range" "deployedBytecode"

#guard (Ratsol.Solc.solcBytecode rangeJson "Range" "bytecode").toOption == some rangeCreationBytes
#guard (Ratsol.Solc.solcBytecode rangeJson "Range" "deployedBytecode").toOption == some rangeRuntimeBytes

/-- `solc`'s `irOptimized` output for `src/mutants/RangeBuggy.sol` in ratsol-examples. -/
def rangeBuggyYul : String := include_str "RangeBuggy.yul"

/-- Runtime object `RangeBuggy_80_deployed`: the mutant whose `else` branch always writes `high`. -/
def rangeBuggyCode : YulContract := yul_runtime% rangeBuggyYul

theorem rangeBuggyCode_read : Ratsol.Yul.readRuntime rangeBuggyYul = .ok rangeBuggyCode := by kernel_rfl

end RatsolTest.Range
