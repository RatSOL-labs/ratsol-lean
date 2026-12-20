import RatsolTest.Owner.Code

/-!
# Owner example: concrete scenarios

The same seven scenarios as `test/Owner.t.sol` in ratsol-examples, which runs them on the real EVM.
Run with `lake exe ownerScenarios`; it exits with a non-zero code if any scenario fails.
-/


open RatsolTest RatsolTest.Owner Ratsol.Abi

def check (failures : IO.Ref Nat) (name got expected : String) : IO Unit := do
  let ok := got = expected
  IO.println s!"{if ok then "PASS" else "FAIL"} {name}: {got}"
  unless ok do failures.modify (· + 1)

def main : IO UInt32 := do
  let failures ← IO.mkRef 0
  let check := check failures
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
  let n ← failures.get
  IO.println s!"{7 - n}/7 scenarios passed"
  return (if n = 0 then 0 else 1)
