import Ratsol.Yul.Elab
import Ratsol.Tactic.KernelRfl
import Ratsol.Yul.Harness
import RatsolTest.Addresses
import RatsolTest.Outcome

/-!
# Receiver example: Yul code

Runtime Yul (`irOptimized`) of `src/Receiver.sol` and `src/mutants/ReceiverBuggy.sol` in
ratsol-examples, produced by `solc` 0.8.39 with the settings in that repository's `foundry.toml`,
read from snapshots of that output (`Receiver.yul`, `ReceiverBuggy.yul`) by the Yul parser, like the
Owner example.

`solc` places `receive` (empty calldata) and `fallback` after the selector `switch`, which has no
`default`. A call whose selector matches no case must therefore fall through the `switch` and run
the statements after it.

The transaction harness (`txStateWith`, `contractAddr`) is `Ratsol.Yul.Harness`.
-/

namespace RatsolTest.Receiver

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Yul

/-- `solc`'s `irOptimized` output for `src/Receiver.sol` in ratsol-examples. -/
def receiverYul : String := include_str "Receiver.yul"

/-- Runtime object `Receiver_24_deployed`. -/
def receiverCode : YulContract := yul_runtime% receiverYul

theorem receiverCode_read : readRuntime receiverYul = .ok receiverCode := by kernel_rfl

/-- `solc`'s `irOptimized` output for `src/mutants/ReceiverBuggy.sol` in ratsol-examples. -/
def receiverBuggyYul : String := include_str "ReceiverBuggy.yul"

/-- Runtime object `ReceiverBuggy_23_deployed`: the mutant whose `fallback` is payable. -/
def receiverBuggyCode : YulContract := yul_runtime% receiverBuggyYul

theorem receiverBuggyCode_read : readRuntime receiverBuggyYul = .ok receiverBuggyCode := by kernel_rfl

def selReceived : Nat := 0x83a6deb5
def selFallbackCalls : Nat := 0x6dbdf9db

/-- Outcome of one call: storage slots 0 (`received`) and 1 (`fallbackCalls`) and the return data. -/
def run (code : YulContract) (received fallbackCalls value : Nat) (calldata : ByteArray) : String :=
  let σ : Storage := ((∅ : Storage).insert (.ofNat 0) (.ofNat received)).insert (.ofNat 1)
    (.ofNat fallbackCalls)
  let summary (s : Yul.State) : String :=
    match s.toSharedState.accountMap.find? contractAddr with
    | none => "no account"
    | some acc =>
      s!"slot0={(acc.storage.findD (.ofNat 0) ⟨0⟩).toNat} slot1={(acc.storage.findD (.ofNat 1) ⟨0⟩).toNat} \
        returndata={(EvmYul.uInt256OfByteArray s.toSharedState.H_return).toNat}"
  match callDispatcher 1000 .none
      (txStateWith code σ (AccountAddress.ofUInt256 (.ofNat alice)) (.ofNat value) calldata) with
  | .error (.Revert d) => showRevert d
  | .error (.YulHalt s _) => s!"Halt {summary s}"
  | .error e => s!"error {repr e}"
  | .ok (s, _) => s!"Ok {summary s}"

end RatsolTest.Receiver
