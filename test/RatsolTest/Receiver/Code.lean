import EvmYul.Yul.YulNotation
import Ratsol.Yul.Harness
import RatsolTest.Addresses

/-!
# Receiver example: Yul code

Runtime Yul (`irOptimized`) of `src/Receiver.sol` and `src/mutants/ReceiverBuggy.sol` in
ratsol-examples, produced by `solc` 0.8.39 with the settings in that repository's `foundry.toml`, with
the same two manual edits as the Owner example (`memoryguard(128)` replaced by `128`, comments
removed). `scripts/check_yul.py` checks that the code below still matches `solc`'s output.

`solc` places `receive` (empty calldata) and `fallback` after the selector `switch`, which has no
`default`. A call whose selector matches no case must therefore fall through the `switch` and run
the statements after it.

The transaction harness (`txStateWith`, `contractAddr`) is `Ratsol.Yul.Harness`.
-/

namespace RatsolTest.Receiver

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Yul

/-- Runtime object `Receiver_24_deployed`, default optimizer sequence. -/
def receiverCode : YulContract :=
{ dispatcher := <s {
    let _1 := 128
    mstore(64, _1)
    if gt(calldatasize(), 3)
    {
        switch shr(224, calldataload(0))
        case 0x6dbdf9db {
            if callvalue() { revert(0, 0) }
            if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
            mstore(_1, sload(1))
            return(_1, 32)
        }
        case 0x83a6deb5 {
            if callvalue() { revert(0, 0) }
            if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
            let _2 := sload(0)
            let memPos := mload(64)
            mstore(memPos, _2)
            return(memPos, 32)
        }
    }
    if iszero(calldatasize())
    {
        let _3 := sload(0x00)
        let sum := 0x00
        sum := add(_3, callvalue())
        if gt(_3, sum)
        {
            mstore(0x00, shl(224, 0x4e487b71))
            mstore(4, 0x11)
            revert(0x00, 0x24)
        }
        sstore(0x00, sum)
        stop()
    }
    if callvalue() { revert(0, 0) }
    let _4 := sload(0x01)
    let sum_1 := add(_4, 0x01)
    if gt(_4, sum_1)
    {
        mstore(0, shl(224, 0x4e487b71))
        mstore(4, 0x11)
        revert(0, 0x24)
    }
    sstore(0x01, sum_1)
    stop()
  } >,
  functions := ∅ }

/-- Runtime object `ReceiverBuggy_23_deployed`: the mutant whose `fallback` is payable. -/
def receiverBuggyCode : YulContract :=
{ dispatcher := <s {
    let _1 := 128
    mstore(64, _1)
    if gt(calldatasize(), 3)
    {
        switch shr(224, calldataload(0))
        case 0x6dbdf9db {
            if callvalue() { revert(0, 0) }
            if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
            mstore(_1, sload(1))
            return(_1, 32)
        }
        case 0x83a6deb5 {
            if callvalue() { revert(0, 0) }
            if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
            let _2 := sload(0)
            let memPos := mload(64)
            mstore(memPos, _2)
            return(memPos, 32)
        }
    }
    if iszero(calldatasize())
    {
        let _3 := sload(0x00)
        let sum := 0x00
        sum := add(_3, callvalue())
        if gt(_3, sum)
        {
            mstore(0x00, shl(224, 0x4e487b71))
            mstore(4, 0x11)
            revert(0x00, 0x24)
        }
        sstore(0x00, sum)
        stop()
    }
    let _4 := sload(0x01)
    let sum_1 := add(_4, 0x01)
    if gt(_4, sum_1)
    {
        mstore(0, shl(224, 0x4e487b71))
        mstore(4, 0x11)
        revert(0, 0x24)
    }
    sstore(0x01, sum_1)
    stop()
  } >,
  functions := ∅ }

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
  | .error .Revert => "Revert"
  | .error (.YulHalt s _) => s!"Halt {summary s}"
  | .error e => s!"error {repr e}"
  | .ok (s, _) => s!"Ok {summary s}"

end RatsolTest.Receiver
