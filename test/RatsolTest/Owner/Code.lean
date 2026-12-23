import EvmYul.Yul.Interpreter
import Ratsol.Yul.Elab
import Ratsol.Solc.Bytecode
import Ratsol.Tactic.KernelRfl
import Ratsol.Abi.Calldata
import Ratsol.Yul.Harness
import Ratsol.VC.Unfold
import RatsolTest.Addresses
import RatsolTest.Outcome
import RatsolTest.Owner.Interface

/-!
# Owner example: Yul code and concrete transactions

Runtime Yul (`irOptimized`) of `src/Owner.sol` and `src/mutants/OwnerBuggy.sol` in ratsol-examples,
produced by `solc` 0.8.39 with the settings in that repository's `foundry.toml` (via-IR, optimizer on,
200 runs, default optimizer sequence, `evmVersion` cancun).

The code is read from snapshots of that output (`Owner.yul`, `OwnerBuggy.yul`, kept current by
`scripts/check_yul.py`) by the Yul parser (`Ratsol.Yul.readRuntime`), with no manual edits. Each
definition comes with a theorem, checked by the kernel, that the parser reads the snapshot as it.

`txState` builds the state for one transaction with `Ratsol.Yul.txStateWith`: the contract with
storage slot 0 set, a caller, a value, and calldata. `run` executes the dispatcher and summarises the
outcome.
-/

namespace RatsolTest.Owner

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Abi Ratsol.Yul

/-- `solc`'s `irOptimized` output for `src/Owner.sol` in ratsol-examples. -/
def ownerYul : String := include_str "Owner.yul"

/-- Runtime object `Owner_30_deployed`. -/
def ownerCode : YulContract := yul_runtime% ownerYul

theorem ownerCode_read : readRuntime ownerYul = .ok ownerCode := by kernel_rfl

/-- Creation code of object `Owner_30`: the constructor, then the runtime object returned. -/
def ownerCreation : YulContract := yul_creation% ownerYul

theorem ownerCreation_read : readCreation ownerYul = .ok ownerCreation := by kernel_rfl

/-- `solc`'s standard JSON output for the same compilation, with its creation and runtime bytecode. -/
def ownerJson : String := include_str "Owner.json"

/-- The creation bytecode `solc` gave `Owner`. -/
def ownerCreationBytes : ByteArray := solc_bytecode% ownerJson "Owner" "bytecode"

/-- The runtime bytecode `solc` gave `Owner`. -/
def ownerRuntimeBytes : ByteArray := solc_bytecode% ownerJson "Owner" "deployedBytecode"

#guard (Ratsol.Solc.solcBytecode ownerJson "Owner" "bytecode").toOption == some ownerCreationBytes
#guard (Ratsol.Solc.solcBytecode ownerJson "Owner" "deployedBytecode").toOption == some ownerRuntimeBytes

/-- `solc`'s `irOptimized` output for `src/mutants/OwnerBuggy.sol` in ratsol-examples. -/
def ownerBuggyYul : String := include_str "OwnerBuggy.yul"

/-- Runtime object `OwnerBuggy_23_deployed`: the mutant without the access check. -/
def ownerBuggyCode : YulContract := yul_runtime% ownerBuggyYul

theorem ownerBuggyCode_read : readRuntime ownerBuggyYul = .ok ownerBuggyCode := by kernel_rfl

/-- `txStateWith` with only storage slot 0 set (to `slot0`); caller and value are numbers. -/
@[vc_unfold]
def txState (code : YulContract) (slot0 caller value : Nat) (calldata : ByteArray) : State :=
  txStateWith code ((∅ : Storage).insert (.ofNat 0) (.ofNat slot0))
    (AccountAddress.ofUInt256 (.ofNat caller)) (.ofNat value) calldata

def slot0Of (s : State) : String :=
  match s.toSharedState.accountMap.find? contractAddr with
  | none => "no account"
  | some acc => s!"slot0={(acc.storage.findD (.ofNat 0) ⟨0⟩).toNat}"

def run (code : YulContract) (slot0 caller value : Nat) (calldata : ByteArray) : String :=
  match callDispatcher 1000 .none (txState code slot0 caller value calldata) with
  | .error (.Revert d) => showRevert d
  | .error (.YulHalt s _) =>
      s!"Halt {slot0Of s} returndata={(EvmYul.uInt256OfByteArray s.toSharedState.H_return).toNat}"
  | .error e => s!"error {repr e}"
  | .ok (s, _) => s!"Ok {slot0Of s}"

end RatsolTest.Owner
