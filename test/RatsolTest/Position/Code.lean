import Ratsol.Tactic.KernelRfl
import Ratsol.Yul.Elab
import RatsolTest.Position.Interface

/-!
# Position example: Yul code

Runtime Yul (`irOptimized`) of `src/Position.sol` and its mutant `src/mutants/PositionBuggy.sol` in
ratsol-examples, produced by `solc` 0.8.39 with the settings in that repository's `foundry.toml`,
read from snapshots of that output (`Position.yul`, `PositionBuggy.yul`) by the Yul parser.

Storage: slot 0 holds `pnl` (`int256`); slot 1 holds `tick` (`int24`, bits 0 to 23), `lower`
(`int24`, bits 24 to 47) and `keeper` (`address`, bits 48 to 207).

`settle` and `charge` add and subtract words, and revert with `Panic(0x11)` when `slt` and `sgt` say
that the result is on the wrong side of an operand. `shift` adds the sign extensions of two `int24`,
which cannot overflow a word, and compares the sum with the ends of `int24`. An `int24` argument that
is not its own `signextend` is rejected.

The mutant's `settle` skips the addition unless `sgt(delta, 0)`.
-/

namespace RatsolTest.Position

open EvmYul EvmYul.Yul EvmYul.Yul.Ast

/-- `solc`'s `irOptimized` output for `src/Position.sol` in ratsol-examples. -/
def positionYul : String := include_str "Position.yul"

/-- Runtime object `Position_83_deployed`. -/
def positionCode : YulContract := yul_runtime% positionYul

theorem positionCode_read : Ratsol.Yul.readRuntime positionYul = .ok positionCode := by kernel_rfl

/-- `solc`'s `irOptimized` output for `src/mutants/PositionBuggy.sol` in ratsol-examples. -/
def positionBuggyYul : String := include_str "PositionBuggy.yul"

/-- The runtime object of `PositionBuggy`, whose `settle` ignores a loss. -/
def positionBuggyCode : YulContract := yul_runtime% positionBuggyYul

theorem positionBuggyCode_read : Ratsol.Yul.readRuntime positionBuggyYul = .ok positionBuggyCode := by
  kernel_rfl

end RatsolTest.Position
