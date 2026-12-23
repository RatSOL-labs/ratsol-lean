import RatsolTest.Token.Code
import Ratsol.Layout.Mapping
import Ratsol.Abi.Calldata
import RatsolTest.Outcome
import RatsolTest.Deployment

/-!
# Token example: concrete scenarios

The same twelve scenarios as `test/Token.t.sol` in ratsol-examples, which runs them on the real EVM.
Run with `lake exe tokenScenarios`; it exits with a non-zero code if any scenario fails.

Scenarios 1 to 10 start from storage they set; 11 and 12 deploy the contract with its creation code
(`RatsolTest.deploy`), with the supply as the constructor argument, and call the runtime code on the
storage the constructor left.

`balanceOf[a]` is set and read at `Ratsol.Layout.mappingSlot 0 a`, and `totalSupply` at slot 1. A
reverted call shows its revert data, which the Foundry tests also check
(`Error("insufficient balance")`, `Panic(0x11)`).
-/

open EvmYul EvmYul.Yul EvmYul.Yul.Ast RatsolTest RatsolTest.Token Ratsol.Abi Ratsol.Layout
  Ratsol.Yul

def check (failures : IO.Ref Nat) (name got expected : String) : IO Unit := do
  let ok := got = expected
  IO.println s!"{if ok then "PASS" else "FAIL"} {name}: {got}"
  unless ok do failures.modify (· + 1)

def slotOf (a : Nat) : UInt256 := mappingSlot (.ofNat 0) (.ofNat a)

/-- Outcome of one call from `caller` on the storage `σ`, summarised as `runToken` does. -/
def runTokenOn (code : YulContract) (σ : Storage) (caller value : Nat) (calldata : ByteArray) :
    String :=
  let summary (s : Yul.State) : String :=
    match s.toSharedState.accountMap.find? contractAddr with
    | none => "no account"
    | some acc =>
      s!"alice={(acc.storage.findD (slotOf alice) ⟨0⟩).toNat} bob={(acc.storage.findD (slotOf bob) ⟨0⟩).toNat} \
        carol={(acc.storage.findD (slotOf carol) ⟨0⟩).toNat} \
        supply={(acc.storage.findD (.ofNat 1) ⟨0⟩).toNat} \
        returndata={(EvmYul.uInt256OfByteArray s.toSharedState.H_return).toNat}"
  match callDispatcher 1000 .none
      (txStateWith code σ (AccountAddress.ofUInt256 (.ofNat caller)) (.ofNat value) calldata) with
  | .error (.Revert d) => showRevert d
  | .error (.YulHalt s _) => s!"Halt {summary s}"
  | .error e => s!"error {repr e}"
  | .ok (s, _) => s!"Ok {summary s}"

/-- Outcome of one call from `caller` with the given balances of alice, bob and carol and the given
total supply: the three balances and the total supply afterwards, and the return data. -/
def runToken (code : YulContract) (aliceBal bobBal carolBal supply caller value : Nat)
    (calldata : ByteArray) : String :=
  runTokenOn code
    (((((∅ : Storage).insert (slotOf alice) (.ofNat aliceBal)).insert (slotOf bob)
      (.ofNat bobBal)).insert (slotOf carol) (.ofNat carolBal)).insert (.ofNat 1) (.ofNat supply))
    caller value calldata

def main : IO UInt32 := do
  let failures ← IO.mkRef 0
  let check := check failures
  let token ← loadCompiled "test/RatsolTest/Token/Token.json" "Token" tokenYul
  -- 1. a transfer moves the amount and returns true
  check "transfer" (runToken tokenCode 10 3 0 0 alice 0 (calldataOf selTransfer [bob, 4]))
    "Halt alice=6 bob=7 carol=0 supply=0 returndata=1"
  -- 2. a transfer of the whole balance (the slot becomes 0)
  check "transfer whole balance" (runToken tokenCode 10 0 0 0 alice 0 (calldataOf selTransfer [bob, 10]))
    "Halt alice=0 bob=10 carol=0 supply=0 returndata=1"
  -- 3. an insufficient balance reverts with Error("insufficient balance")
  check "insufficient balance reverts" (runToken tokenCode 3 0 0 0 alice 0 (calldataOf selTransfer [bob, 4]))
    insufficientBalanceRevert
  -- 4. a transfer to oneself keeps the balance
  check "transfer to self" (runToken tokenCode 10 0 0 0 alice 0 (calldataOf selTransfer [alice, 4]))
    "Halt alice=10 bob=0 carol=0 supply=0 returndata=1"
  -- 5. other balances and the total supply are unchanged
  check "transfer keeps others" (runToken tokenCode 10 0 5 100 alice 0 (calldataOf selTransfer [bob, 4]))
    "Halt alice=6 bob=4 carol=5 supply=100 returndata=1"
  -- 6. the receiver's balance overflows: checked arithmetic panics with Panic(0x11)
  check "receiver overflow panics"
    (runToken tokenCode 1 (2 ^ 256 - 1) 0 0 alice 0 (calldataOf selTransfer [bob, 1]))
    panicOverflowRevert
  -- 7. transfer is not payable
  check "transfer with value reverts" (runToken tokenCode 10 0 0 0 alice 1 (calldataOf selTransfer [bob, 4]))
    "Revert"
  -- 8. an address argument with bits above 160 reverts
  check "dirty address reverts"
    (runToken tokenCode 10 0 0 0 alice 0 (calldataOf selTransfer [2 ^ 160 + bob, 4]))
    "Revert"
  -- 9. getters balanceOf(bob) and totalSupply(), called by alice
  check "getter balanceOf" (runToken tokenCode 0 9 0 100 alice 0 (calldataOf selBalanceOf [bob]))
    "Halt alice=0 bob=9 carol=0 supply=100 returndata=9"
  check "getter totalSupply" (runToken tokenCode 0 9 0 100 alice 0 (calldataOf selTotalSupply []))
    "Halt alice=0 bob=9 carol=0 supply=100 returndata=100"
  -- 10. mutant: a transfer to oneself raises the balance by the amount
  check "mutant: transfer to self mints"
    (runToken tokenBuggyCode 10 0 0 0 alice 0 (calldataOf selTransfer [alice, 4]))
    "Halt alice=14 bob=0 carol=0 supply=0 returndata=1"
  -- 11. alice deploys: the constructor mints the supply to her
  check "constructor mints"
    (deployThen token tokenCreation alice 0 (abiWords [100])
      (runTokenOn tokenCode · bob 0 (calldataOf selBalanceOf [alice])))
    "Halt alice=100 bob=0 carol=0 supply=100 returndata=100"
  -- 12. after the deployment, alice transfers part of the supply
  check "transfer after deployment"
    (deployThen token tokenCreation alice 0 (abiWords [100])
      (runTokenOn tokenCode · alice 0 (calldataOf selTransfer [bob, 30])))
    "Halt alice=70 bob=30 carol=0 supply=100 returndata=1"
  let n ← failures.get
  IO.println s!"{13 - n}/13 checks passed (12 scenarios)"
  return (if n = 0 then 0 else 1)
