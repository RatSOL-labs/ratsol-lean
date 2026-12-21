import RatsolTest.Receiver.Code
import Ratsol.Abi.Calldata

/-!
# Receiver example: concrete scenarios

The same eight scenarios as `test/Receiver.t.sol` in ratsol-examples, which runs them on the real
EVM. Run with `lake exe receiverScenarios`; it exits with a non-zero code if any scenario fails.
-/

open RatsolTest RatsolTest.Receiver Ratsol.Abi

def check (failures : IO.Ref Nat) (name got expected : String) : IO Unit := do
  let ok := got = expected
  IO.println s!"{if ok then "PASS" else "FAIL"} {name}: {got}"
  unless ok do failures.modify (· + 1)

/-- Calldata with a selector that matches no function. -/
def unknownSelector : ByteArray := ⟨#[0x12, 0x34, 0x56, 0x78]⟩

def main : IO UInt32 := do
  let failures ← IO.mkRef 0
  let check := check failures
  -- 1. plain ether transfer: receive adds the value
  check "plain transfer is counted" (run receiverCode 0 0 5 .empty)
    "Halt slot0=5 slot1=0 returndata=0"
  -- 2. empty calldata without value: receive runs and adds 0
  check "empty call without value" (run receiverCode 0 0 0 .empty)
    "Halt slot0=0 slot1=0 returndata=0"
  -- 3. unknown selector: falls through the switch to fallback
  check "unknown selector runs fallback" (run receiverCode 0 0 0 unknownSelector)
    "Halt slot0=0 slot1=1 returndata=0"
  -- 4. unknown selector with value: fallback is not payable
  check "unknown selector with value reverts" (run receiverCode 0 0 1 unknownSelector)
    "Revert"
  -- 5. calldata shorter than a selector: fallback
  check "short calldata runs fallback" (run receiverCode 0 0 0 ⟨#[0x01, 0x02]⟩)
    "Halt slot0=0 slot1=1 returndata=0"
  -- 6. getter received()
  check "getter" (run receiverCode 7 0 0 (calldataOf selReceived []))
    "Halt slot0=7 slot1=0 returndata=7"
  -- 7. receive overflows: checked arithmetic panics
  check "overflow panics" (run receiverCode (2 ^ 256 - 1) 0 1 .empty)
    panicOverflowRevert
  -- 8. mutant: a payable fallback keeps the value sent with an unknown selector
  check "mutant: unknown selector keeps value" (run receiverBuggyCode 0 0 1 unknownSelector)
    "Halt slot0=0 slot1=1 returndata=0"
  let n ← failures.get
  IO.println s!"{8 - n}/8 scenarios passed"
  return (if n = 0 then 0 else 1)
