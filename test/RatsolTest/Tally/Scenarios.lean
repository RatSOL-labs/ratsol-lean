import RatsolTest.Tally.Code
import Ratsol.Layout.Mapping
import Ratsol.Abi.Calldata
import RatsolTest.Outcome
import RatsolTest.Deployment

/-!
# Tally example: concrete scenarios

The same twelve scenarios as `test/Tally.t.sol` in ratsol-examples, which runs them on the real EVM.
Run with `lake exe tallyScenarios`; it exits with a non-zero code if any scenario fails.

`counts[a]` is set and read at `Ratsol.Layout.mappingSlot 0 a`, `total` at slot 1, and `cap` is 10
(slot 2) in every scenario, as the Foundry tests' constructor sets it. Scenarios 1 to 9 start from
storage they set; 10 to 12 deploy the contract with its creation code (`RatsolTest.deploy`), with the
cap as the constructor argument, and call the runtime code on the storage the constructor left.
-/

open EvmYul EvmYul.Yul EvmYul.Yul.Ast RatsolTest RatsolTest.Tally Ratsol.Abi Ratsol.Layout
  Ratsol.Yul

def check (failures : IO.Ref Nat) (name got expected : String) : IO Unit := do
  let ok := got = expected
  IO.println s!"{if ok then "PASS" else "FAIL"} {name}: {got}"
  unless ok do failures.modify (· + 1)

def slotOf (a : Nat) : UInt256 := mappingSlot (.ofNat 0) (.ofNat a)

/-- Outcome of one call from `caller` on the storage `σ`, summarised as `runTally` does. -/
def runTallyOn (code : YulContract) (σ : Storage) (caller value : Nat) (calldata : ByteArray) :
    String :=
  let summary (s : Yul.State) : String :=
    match s.toSharedState.accountMap.find? contractAddr with
    | none => "no account"
    | some acc =>
      s!"alice={(acc.storage.findD (slotOf alice) ⟨0⟩).toNat} bob={(acc.storage.findD (slotOf bob) ⟨0⟩).toNat} \
        total={(acc.storage.findD (.ofNat 1) ⟨0⟩).toNat} \
        returndata={(EvmYul.uInt256OfByteArray s.toSharedState.H_return).toNat}"
  match callDispatcher 1000 .none
      (txStateWith code σ (AccountAddress.ofUInt256 (.ofNat caller)) (.ofNat value) calldata) with
  | .error (.Revert d) => showRevert d
  | .error (.YulHalt s _) => s!"Halt {summary s}"
  | .error e => s!"error {repr e}"
  | .ok (s, _) => s!"Ok {summary s}"

/-- Outcome of one call from `caller` with the given counts of alice and bob and the given total:
the two counts and the total afterwards, and the return data. -/
def runTally (code : YulContract) (aliceCount bobCount total caller value : Nat) (calldata : ByteArray) :
    String :=
  runTallyOn code
    (((((∅ : Storage).insert (slotOf alice) (.ofNat aliceCount)).insert (slotOf bob)
      (.ofNat bobCount)).insert (.ofNat 1) (.ofNat total)).insert (.ofNat 2) (.ofNat 10))
    caller value calldata

def main : IO UInt32 := do
  let failures ← IO.mkRef 0
  let check := check failures
  let tally ← loadCompiled "test/RatsolTest/Tally/Tally.json" "Tally" tallyYul
  -- 1. an addition below the cap is credited in full
  check "add below cap" (runTally tallyCode 2 0 5 alice 0 (calldataOf selAdd [3]))
    "Halt alice=5 bob=0 total=8 returndata=0"
  -- 2. an addition above the cap is credited as the cap
  check "add above cap" (runTally tallyCode 0 0 0 alice 0 (calldataOf selAdd [25]))
    "Halt alice=10 bob=0 total=10 returndata=0"
  -- 3. an addition at the cap
  check "add at cap" (runTally tallyCode 0 0 0 alice 0 (calldataOf selAdd [10]))
    "Halt alice=10 bob=0 total=10 returndata=0"
  -- 4. another user's count is unchanged
  check "add keeps other counts" (runTally tallyCode 0 9 9 alice 0 (calldataOf selAdd [4]))
    "Halt alice=4 bob=9 total=13 returndata=0"
  -- 5. add is not payable
  check "add with value reverts" (runTally tallyCode 0 0 0 alice 1 (calldataOf selAdd [3]))
    "Revert"
  -- 6. the count overflows: checked arithmetic panics
  check "count overflow panics" (runTally tallyCode (2 ^ 256 - 1) 0 0 alice 0 (calldataOf selAdd [1]))
    panicOverflowRevert
  -- 7. the total overflows: checked arithmetic panics
  check "total overflow panics" (runTally tallyCode 0 0 (2 ^ 256 - 1) alice 0 (calldataOf selAdd [1]))
    panicOverflowRevert
  -- 8. getter counts(bob), called by alice
  check "getter" (runTally tallyCode 0 9 0 alice 0 (calldataOf selCounts [bob]))
    "Halt alice=0 bob=9 total=0 returndata=9"
  -- 9. mutant: an addition above the cap is credited in full
  check "mutant: add above cap" (runTally tallyBuggyCode 0 0 0 alice 0 (calldataOf selAdd [25]))
    "Halt alice=25 bob=0 total=25 returndata=0"
  -- 10. the constructor stores the cap, and the getter returns it
  check "constructor sets cap"
    (deployThen tally tallyCreation alice 0 (abiWords [10])
      (runTallyOn tallyCode · bob 0 (calldataOf selCap [])))
    "Halt alice=0 bob=0 total=0 returndata=10"
  -- 11. after the deployment, an addition above the cap is credited as the cap
  check "add above cap after deployment"
    (deployThen tally tallyCreation alice 0 (abiWords [10])
      (runTallyOn tallyCode · alice 0 (calldataOf selAdd [25])))
    "Halt alice=10 bob=0 total=10 returndata=0"
  -- 12. a constructor argument shorter than a word reverts
  check "short constructor argument reverts"
    (deployThen tally tallyCreation alice 0 ⟨#[1, 2, 3]⟩
      (runTallyOn tallyCode · bob 0 (calldataOf selCap [])))
    "Revert"
  let n ← failures.get
  IO.println s!"{12 - n}/12 scenarios passed"
  return (if n = 0 then 0 else 1)
