import RatsolTest.Vault.Code
import Ratsol.Layout.Mapping
import Ratsol.Abi.Calldata
import RatsolTest.Outcome

/-!
# Vault example: concrete scenarios

The same ten scenarios as `test/Vault.t.sol` in ratsol-examples, which runs them on the real EVM.
Run with `lake exe vaultScenarios`; it exits with a non-zero code if any scenario fails.

Balances are set and read at `Ratsol.Layout.mappingSlot 0 a`, computed with the real keccak256 of the
compiled code. The Foundry tests compute the slot independently (`keccak256(abi.encode(a, 0))`), so
matching results also check `mappingSlot` against Solidity's layout.
-/

open EvmYul EvmYul.Yul EvmYul.Yul.Ast RatsolTest RatsolTest.Vault Ratsol.Abi Ratsol.Layout
  Ratsol.Yul

def check (failures : IO.Ref Nat) (name got expected : String) : IO Unit := do
  let ok := got = expected
  IO.println s!"{if ok then "PASS" else "FAIL"} {name}: {got}"
  unless ok do failures.modify (· + 1)

def slotOf (a : Nat) : UInt256 := mappingSlot (.ofNat 0) (.ofNat a)

/-- Outcome of one call from `caller` with the given balances of alice and bob: the two balances
afterwards and the return data. -/
def runVault (code : YulContract) (aliceBal bobBal caller value : Nat) (calldata : ByteArray) : String :=
  let σ : Storage := ((∅ : Storage).insert (slotOf alice) (.ofNat aliceBal)).insert (slotOf bob)
    (.ofNat bobBal)
  let summary (s : Yul.State) : String :=
    match s.toSharedState.accountMap.find? contractAddr with
    | none => "no account"
    | some acc =>
      s!"alice={(acc.storage.findD (slotOf alice) ⟨0⟩).toNat} bob={(acc.storage.findD (slotOf bob) ⟨0⟩).toNat} \
        returndata={(EvmYul.uInt256OfByteArray s.toSharedState.H_return).toNat}"
  match callDispatcher 1000 .none
      (txStateWith code σ (AccountAddress.ofUInt256 (.ofNat caller)) (.ofNat value) calldata) with
  | .error (.Revert d) => showRevert d
  | .error (.YulHalt s _) => s!"Halt {summary s}"
  | .error e => s!"error {repr e}"
  | .ok (s, _) => s!"Ok {summary s}"

def main : IO UInt32 := do
  let failures ← IO.mkRef 0
  let check := check failures
  -- 1. deposit adds msg.value to the caller's balance only
  check "deposit credits" (runVault vaultCode 2 0 alice 5 (calldataOf selDeposit []))
    "Halt alice=7 bob=0 returndata=0"
  -- 2. withdraw within the balance debits it
  check "withdraw debits" (runVault vaultCode 7 0 alice 0 (calldataOf selWithdraw [3]))
    "Halt alice=4 bob=0 returndata=0"
  -- 3. withdraw the whole balance (the slot becomes 0)
  check "withdraw whole balance" (runVault vaultCode 7 0 alice 0 (calldataOf selWithdraw [7]))
    "Halt alice=0 bob=0 returndata=0"
  -- 4. withdraw more than the balance reverts
  check "withdraw too much reverts" (runVault vaultCode 7 0 alice 0 (calldataOf selWithdraw [8]))
    "Revert"
  -- 5. withdraw leaves another user's balance unchanged
  check "withdraw keeps other balances" (runVault vaultCode 7 9 alice 0 (calldataOf selWithdraw [3]))
    "Halt alice=4 bob=9 returndata=0"
  -- 6. withdraw is not payable
  check "withdraw with value reverts" (runVault vaultCode 7 0 alice 1 (calldataOf selWithdraw [3]))
    "Revert"
  -- 7. getter balances(bob), called by alice
  check "getter" (runVault vaultCode 0 9 alice 0 (calldataOf selBalances [bob]))
    "Halt alice=0 bob=9 returndata=9"
  -- 8. deposit overflows: checked arithmetic panics
  check "deposit overflow panics" (runVault vaultCode (2 ^ 256 - 1) 0 alice 1 (calldataOf selDeposit []))
    panicOverflowRevert
  -- 9. mutant: withdrawing more than the balance wraps around
  check "mutant: withdraw too much wraps" (runVault vaultBuggyCode 7 0 alice 0 (calldataOf selWithdraw [8]))
    s!"Halt alice={2 ^ 256 - 1} bob=0 returndata=0"
  -- 10. mutant: an unchecked deposit that overflows wraps around
  check "mutant: unchecked deposit wraps"
    (runVault vaultUncheckedDepositCode (2 ^ 256 - 1) 0 alice 2 (calldataOf selDeposit []))
    "Halt alice=1 bob=0 returndata=0"
  let n ← failures.get
  IO.println s!"{10 - n}/10 scenarios passed"
  return (if n = 0 then 0 else 1)
