import Ratsol.Yul.Elab
import Ratsol.Solc.Bytecode
import Ratsol.Tactic.KernelRfl
import Ratsol.Yul.Harness
import RatsolTest.Addresses
import RatsolTest.Token.Interface

/-!
# Token example: Yul code

Runtime Yul (`irOptimized`) of `src/Token.sol` and its mutant `src/mutants/TokenBuggy.sol` in
ratsol-examples, produced by `solc` 0.8.39 with the settings in that repository's `foundry.toml`,
read from snapshots of that output (`Token.yul`, `TokenBuggy.yul`) by the Yul parser.

Storage: `balanceOf`, a `mapping(address => uint256)`, at slot 0; `totalSupply` at slot 1.

`transfer(to, amount)` first checks the caller's balance with `require` and a message: if it is
below `amount`, the call reverts with `Error("insufficient balance")`, written to memory from the
free memory pointer (the message is a Yul string literal). It then subtracts with `solc`'s checked
subtraction (`diff := sub(x, y)`, panic `0x11` if `gt(diff, x)`), writes the caller's balance, adds
with the checked addition, writes the receiver's balance, and returns `true`. The receiver's slot
is computed after the caller's balance is written, so a transfer to oneself reads the new balance.

The mutant reads both balances before writing either.
-/

namespace RatsolTest.Token

open EvmYul EvmYul.Yul EvmYul.Yul.Ast

/-- `solc`'s `irOptimized` output for `src/Token.sol` in ratsol-examples. -/
def tokenYul : String := include_str "Token.yul"

/-- Runtime object `Token_61_deployed`. -/
def tokenCode : YulContract := yul_runtime% tokenYul

theorem tokenCode_read : Ratsol.Yul.readRuntime tokenYul = .ok tokenCode := by kernel_rfl

/-- Creation code of object `Token_61`: the constructor, then the runtime object returned. -/
def tokenCreation : YulContract := yul_creation% tokenYul

theorem tokenCreation_read : Ratsol.Yul.readCreation tokenYul = .ok tokenCreation := by kernel_rfl

/-- `solc`'s standard JSON output for the same compilation, with its creation and runtime bytecode. -/
def tokenJson : String := include_str "Token.json"

/-- The creation bytecode `solc` gave `Token`. -/
def tokenCreationBytes : ByteArray := solc_bytecode% tokenJson "Token" "bytecode"

/-- The runtime bytecode `solc` gave `Token`. -/
def tokenRuntimeBytes : ByteArray := solc_bytecode% tokenJson "Token" "deployedBytecode"

#guard (Ratsol.Solc.solcBytecode tokenJson "Token" "bytecode").toOption == some tokenCreationBytes
#guard (Ratsol.Solc.solcBytecode tokenJson "Token" "deployedBytecode").toOption == some tokenRuntimeBytes

/-- `solc`'s `irOptimized` output for `src/mutants/TokenBuggy.sol` in ratsol-examples. -/
def tokenBuggyYul : String := include_str "TokenBuggy.yul"

/-- Runtime object `TokenBuggy_75_deployed`: the mutant that reads both balances first. -/
def tokenBuggyCode : YulContract := yul_runtime% tokenBuggyYul

theorem tokenBuggyCode_read : Ratsol.Yul.readRuntime tokenBuggyYul = .ok tokenBuggyCode := by kernel_rfl

end RatsolTest.Token
