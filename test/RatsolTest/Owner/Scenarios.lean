import RatsolTest.Owner.Code
import RatsolTest.Deployment

/-!
# Owner example: concrete scenarios

The same nine scenarios as `test/Owner.t.sol` in ratsol-examples, which runs them on the real EVM.
Run with `lake exe ownerScenarios`; it exits with a non-zero code if any scenario fails.

Scenarios 1 to 7 start from storage they set; 8 and 9 deploy the contract with its creation code
(`RatsolTest.deploy`) and call the runtime code on the storage the constructor left.
-/


open EvmYul EvmYul.Yul EvmYul.Yul.Ast RatsolTest RatsolTest.Owner Ratsol.Abi Ratsol.Yul

def check (failures : IO.Ref Nat) (name got expected : String) : IO Unit := do
  let ok := got = expected
  IO.println s!"{if ok then "PASS" else "FAIL"} {name}: {got}"
  unless ok do failures.modify (· + 1)

/-- `run` on the storage `σ`. -/
def runOn (code : YulContract) (σ : Storage) (caller value : Nat) (calldata : ByteArray) : String :=
  match callDispatcher 1000 .none
      (txStateWith code σ (AccountAddress.ofUInt256 (.ofNat caller)) (.ofNat value) calldata) with
  | .error (.Revert d) => showRevert d
  | .error (.YulHalt s _) =>
      s!"Halt {slot0Of s} returndata={(EvmYul.uInt256OfByteArray s.toSharedState.H_return).toNat}"
  | .error e => s!"error {repr e}"
  | .ok (s, _) => s!"Ok {slot0Of s}"

def main : IO UInt32 := do
  let failures ← IO.mkRef 0
  let check := check failures
  let owner ← loadCompiled "test/RatsolTest/Owner/Owner.json" "Owner" ownerYul
  -- 1. owner (alice) changes owner to bob: succeeds, slot0 = bob
  check "owner sets owner" (run ownerCode alice alice 0 (calldataOf selSetOwner [bob]))
    s!"Halt slot0={bob} returndata=0"
  -- 2. non-owner (bob) tries: reverts
  check "non-owner reverts" (run ownerCode alice bob 0 (calldataOf selSetOwner [bob]))
    "Revert"
  -- 3. getter owner() returns alice
  check "getter" (run ownerCode alice bob 0 (calldataOf selOwner []))
    s!"Halt slot0={alice} returndata={alice}"
  -- 4. setOwner with msg.value > 0: reverts (non-payable)
  check "value reverts" (run ownerCode alice alice 1 (calldataOf selSetOwner [bob]))
    "Revert"
  -- 5. dirty address argument (upper bits set): reverts
  check "dirty address reverts" (run ownerCode alice alice 0 (calldataOf selSetOwner [2 ^ 200 + bob]))
    "Revert"
  -- 6. packing: upper 96 bits of slot 0 are preserved
  check "upper bits preserved"
    (run ownerCode (2 ^ 170 + alice) alice 0 (calldataOf selSetOwner [bob]))
    s!"Halt slot0={2 ^ 170 + bob} returndata=0"
  -- 7. mutant: non-owner succeeds (this is the bug a proof must catch)
  check "mutant: non-owner succeeds" (run ownerBuggyCode alice bob 0 (calldataOf selSetOwner [bob]))
    s!"Halt slot0={bob} returndata=0"
  -- 8. alice deploys: the constructor makes her the owner, and the getter returns her
  check "constructor sets owner"
    (deployThen owner ownerCreation alice 0 .empty (runOn ownerCode · bob 0 (calldataOf selOwner [])))
    s!"Halt slot0={alice} returndata={alice}"
  -- 9. the constructor is not payable
  check "constructor with value reverts"
    (deployThen owner ownerCreation alice 1 .empty (runOn ownerCode · bob 0 (calldataOf selOwner [])))
    "Revert"
  let n ← failures.get
  IO.println s!"{9 - n}/9 scenarios passed"
  return (if n = 0 then 0 else 1)
