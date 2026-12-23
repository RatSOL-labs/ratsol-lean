import RatsolTest.Range.Code
import Ratsol.Abi.Calldata
import RatsolTest.Outcome
import RatsolTest.Deployment

/-!
# Range example: concrete scenarios

The same thirteen scenarios as `test/Range.t.sol` in ratsol-examples, which runs them on the real EVM.
Run with `lake exe rangeScenarios`; it exits with a non-zero code if any scenario fails.

Storage is set as two whole words: slot 0 is `low + high * 2^128`, slot 1 is
`keeper + frozen * 2^160`. After a call the four fields are read back from the same bits. A reverted
call shows its revert data, which the Foundry tests also check (`Error("frozen")`,
`Error("not keeper")`, `Panic(0x01)`). Scenarios 1 to 12 start from storage they set; 13 deploys the
contract with its creation code (`RatsolTest.deploy`) and calls the runtime code on the storage the
constructor left.
-/

open EvmYul EvmYul.Yul EvmYul.Yul.Ast RatsolTest RatsolTest.Range Ratsol.Abi Ratsol.Yul

def check (failures : IO.Ref Nat) (name got expected : String) : IO Unit := do
  let ok := got = expected
  IO.println s!"{if ok then "PASS" else "FAIL"} {name}: {got}"
  unless ok do failures.modify (· + 1)

/-- Outcome of one call from `caller` on the storage `σ`, summarised as `runRange` does. -/
def runRangeOn (code : YulContract) (σ : Storage) (caller value : Nat) (calldata : ByteArray) :
    String :=
  let summary (s : Yul.State) : String :=
    match s.toSharedState.accountMap.find? contractAddr with
    | none => "no account"
    | some acc =>
      let w0 := (acc.storage.findD (.ofNat 0) ⟨0⟩).toNat
      let w1 := (acc.storage.findD (.ofNat 1) ⟨0⟩).toNat
      s!"low={w0 % 2 ^ 128} high={w0 / 2 ^ 128} keeper={w1 % 2 ^ 160} frozen={w1 / 2 ^ 160} \
        returndata={(EvmYul.uInt256OfByteArray s.toSharedState.H_return).toNat}"
  match callDispatcher 1000 .none
      (txStateWith code σ (AccountAddress.ofUInt256 (.ofNat caller)) (.ofNat value) calldata) with
  | .error (.Revert d) => showRevert d
  | .error (.YulHalt s _) => s!"Halt {summary s}"
  | .error e => s!"error {repr e}"
  | .ok (s, _) => s!"Ok {summary s}"

/-- Outcome of one call from `caller` with the given fields in storage: the four fields afterwards,
and the return data. -/
def runRange (code : YulContract) (low high keeper : Nat) (frozen : Bool) (caller value : Nat)
    (calldata : ByteArray) : String :=
  runRangeOn code
    (((∅ : Storage).insert (.ofNat 0) (.ofNat (low + high * 2 ^ 128))).insert (.ofNat 1)
      (.ofNat (keeper + (if frozen then 1 else 0) * 2 ^ 160)))
    caller value calldata

def main : IO UInt32 := do
  let failures ← IO.mkRef 0
  let check := check failures
  let range ← loadCompiled "test/RatsolTest/Range/Range.json" "Range" rangeYul
  -- 1. a value below the range lowers low and keeps high
  check "include lowers low" (runRange rangeCode 5 9 0 false alice 0 (calldataOf selInclude [3]))
    "Halt low=3 high=9 keeper=0 frozen=0 returndata=0"
  -- 2. a value above the range raises high and keeps low
  check "include raises high" (runRange rangeCode 5 9 0 false alice 0 (calldataOf selInclude [12]))
    "Halt low=5 high=12 keeper=0 frozen=0 returndata=0"
  -- 3. a value inside the range changes nothing
  check "include inside keeps range" (runRange rangeCode 5 9 0 false alice 0 (calldataOf selInclude [7]))
    "Halt low=5 high=9 keeper=0 frozen=0 returndata=0"
  -- 4. a frozen range reverts with Error("frozen")
  check "frozen reverts" (runRange rangeCode 5 9 alice true alice 0 (calldataOf selInclude [3]))
    frozenRevert
  -- 5. a stored range with low > high fails the assert: Panic(0x01)
  check "broken range fails assert" (runRange rangeCode 9 5 0 false alice 0 (calldataOf selInclude [7]))
    panicAssertRevert
  -- 6. an argument with bits above 127 is not a uint128
  check "dirty uint128 reverts"
    (runRange rangeCode 5 9 0 false alice 0 (calldataOf selInclude [2 ^ 128 + 3])) "Revert"
  -- 7. include is not payable
  check "include with value reverts" (runRange rangeCode 5 9 0 false alice 1 (calldataOf selInclude [3]))
    "Revert"
  -- 8. the keeper sets frozen, and keeper stays as it was
  check "keeper freezes" (runRange rangeCode 0 0 alice false alice 0 (calldataOf selSetFrozen [1]))
    s!"Halt low=0 high=0 keeper={alice} frozen=1 returndata=0"
  -- 9. anyone else reverts with Error("not keeper")
  check "other cannot freeze" (runRange rangeCode 0 0 alice false bob 0 (calldataOf selSetFrozen [1]))
    notKeeperRevert
  -- 10. an argument other than 0 or 1 is not a bool
  check "dirty bool reverts" (runRange rangeCode 0 0 alice false alice 0 (calldataOf selSetFrozen [2]))
    "Revert"
  -- 11. getters, called by bob
  check "getter low" (runRange rangeCode 5 9 alice true bob 0 (calldataOf selLow []))
    s!"Halt low=5 high=9 keeper={alice} frozen=1 returndata=5"
  check "getter high" (runRange rangeCode 5 9 alice true bob 0 (calldataOf selHigh []))
    s!"Halt low=5 high=9 keeper={alice} frozen=1 returndata=9"
  check "getter keeper" (runRange rangeCode 5 9 alice true bob 0 (calldataOf selKeeper []))
    s!"Halt low=5 high=9 keeper={alice} frozen=1 returndata={alice}"
  check "getter frozen" (runRange rangeCode 5 9 alice true bob 0 (calldataOf selFrozen []))
    s!"Halt low=5 high=9 keeper={alice} frozen=1 returndata=1"
  -- 12. mutant: a value inside the range lowers high
  check "mutant: include inside shrinks"
    (runRange rangeBuggyCode 5 9 0 false alice 0 (calldataOf selInclude [7]))
    "Halt low=5 high=7 keeper=0 frozen=0 returndata=0"
  -- 13. alice deploys with start 7: the range is [7, 7], she is the keeper, it is not frozen
  check "constructor sets range"
    (deployThen range rangeCreation alice 0 (abiWords [7])
      (runRangeOn rangeCode · bob 0 (calldataOf selKeeper [])))
    s!"Halt low=7 high=7 keeper={alice} frozen=0 returndata={alice}"
  let n ← failures.get
  IO.println s!"{16 - n}/16 checks passed (13 scenarios)"
  return (if n = 0 then 0 else 1)
