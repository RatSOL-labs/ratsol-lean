import EvmYul.Yul.Interpreter
import EvmYul.Yul.YulNotation

/-!
# Owner example: Yul code and a transaction harness

Runtime Yul (`irOptimized`) of `src/Owner.sol` and `src/mutants/OwnerBuggy.sol` in ratsol-examples,
produced by `solc` 0.8.26 with the settings in that repository's `foundry.toml` (via-IR, optimizer on,
200 runs, default optimizer sequence, `evmVersion` cancun).

Manual edits to the `solc` output, required until Ratsol has its own Yul parser:
- `memoryguard(0x80)` replaced by `0x80` (EVMYulLean's notation does not support `memoryguard`);
- source comments removed.

`scripts/check_owner_yul.py` checks that the code below is token-for-token identical to the current
`solc` output after these two edits.

`txState` builds the state for one transaction: the contract with storage slot 0 set, a caller, a value,
and calldata. `run` executes the dispatcher and summarises the outcome.
-/

namespace RatsolTest.Owner

open EvmYul EvmYul.Yul EvmYul.Yul.Ast

/-- Runtime object `Owner_30_deployed`, default optimizer sequence. -/
def ownerCode : YulContract :=
{ dispatcher := <s {
    let _1 := 0x80
    mstore(64, _1)
    if iszero(lt(calldatasize(), 4))
    {
        switch shr(224, calldataload(0))
        case 0x13af4035 {
            if callvalue() { revert(0, 0) }
            if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
            let value := calldataload(4)
            let _2 := and(value, sub(shl(160, 1), 1))
            if iszero(eq(value, _2)) { revert(0, 0) }
            let _3 := sload(0)
            if iszero(eq(caller(), and(_3, sub(shl(160, 1), 1)))) { revert(0, 0) }
            sstore(0, or(and(_3, shl(160, 0xffffffffffffffffffffffff)), _2))
            return(0, 0)
        }
        case 0x8da5cb5b {
            if callvalue() { revert(0, 0) }
            if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
            mstore(_1, and(sload(0), sub(shl(160, 1), 1)))
            return(_1, 32)
        }
    }
    revert(0, 0)
  } >,
  functions := ∅ }

/-- Runtime object `OwnerBuggy_23_deployed`: the mutant without the access check. -/
def ownerBuggyCode : YulContract :=
{ dispatcher := <s {
    let _1 := 0x80
    mstore(64, _1)
    if iszero(lt(calldatasize(), 4))
    {
        switch shr(224, calldataload(0))
        case 0x13af4035 {
            if callvalue() { revert(0, 0) }
            if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
            let value := calldataload(4)
            let _2 := and(value, sub(shl(160, 1), 1))
            if iszero(eq(value, _2)) { revert(0, 0) }
            sstore(0, or(and(sload(0), shl(160, 0xffffffffffffffffffffffff)), _2))
            return(0, 0)
        }
        case 0x8da5cb5b {
            if callvalue() { revert(0, 0) }
            if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
            mstore(_1, and(sload(0), sub(shl(160, 1), 1)))
            return(_1, 32)
        }
    }
    revert(0, 0)
  } >,
  functions := ∅ }

def contractAddr : AccountAddress := AccountAddress.ofUInt256 (.ofNat 0xC0DE)
def alice : Nat := 0xA11CE
def bob : Nat := 0xB0B

/-- Big-endian bytes of `n`, `len` bytes long. -/
def beBytes (len n : Nat) : List UInt8 :=
  (List.range len).reverse.map (fun i => UInt8.ofNat (n / 256 ^ i % 256))

def calldataOf (selector : Nat) (args : List Nat) : ByteArray :=
  ⟨⟨beBytes 4 selector ++ (args.map (beBytes 32)).flatten⟩⟩

def selSetOwner : Nat := 0x13af4035
def selOwner : Nat := 0x8da5cb5b

/-- One transaction against the contract at `contractAddr`, whose storage is `storage`:
    `caller` calls it with `value` wei and `calldata`. Everything else in the state is default. -/
def txStateWith (code : YulContract) (storage : Storage) (caller : AccountAddress) (value : UInt256)
    (calldata : ByteArray) : State :=
  let account : Account .Yul :=
    { code := code
    , balance := ⟨0⟩
    , nonce := ⟨0⟩
    , storage := storage
    , tstorage := ∅ }
  let shared : SharedState .Yul :=
    { accountMap := Batteries.RBMap.insert ∅ contractAddr account
    , σ₀ := ∅
    , totalGasUsedInBlock := 0
    , transactionReceipts := #[]
    , substate := Inhabited.default
    , executionEnv :=
        { calldata := calldata
        , code := code
        , codeOwner := contractAddr
        , source := caller
        , weiValue := value
        , sender := caller
        , gasPrice := 0
        , header := (Inhabited.default : BlockHeader)
        , depth := 0
        , perm := true
        , blobVersionedHashes := [] }
    , blocks := ∅
    , genesisBlockHeader := Inhabited.default
    , createdAccounts := ∅
    , gasAvailable := ⟨0⟩
    , activeWords := ⟨0⟩
    , memory := ByteArray.mk #[]
    , returnData := ByteArray.mk #[]
    , H_return := ByteArray.mk #[] }
  .Ok shared ∅

/-- Concrete version: only storage slot 0 is set (to `slot0`); caller and value are numbers. -/
def txState (code : YulContract) (slot0 caller value : Nat) (calldata : ByteArray) : State :=
  txStateWith code ((∅ : Storage).insert (.ofNat 0) (.ofNat slot0))
    (AccountAddress.ofUInt256 (.ofNat caller)) (.ofNat value) calldata

def slot0Of (s : State) : String :=
  match s.toSharedState.accountMap.find? contractAddr with
  | none => "no account"
  | some acc => s!"slot0={(acc.storage.findD (.ofNat 0) ⟨0⟩).toNat}"

def run (code : YulContract) (slot0 caller value : Nat) (calldata : ByteArray) : String :=
  match callDispatcher 1000 .none (txState code slot0 caller value calldata) with
  | .error .Revert => "Revert"
  | .error (.YulHalt s _) =>
      s!"Halt {slot0Of s} returndata={(EvmYul.uInt256OfByteArray s.toSharedState.H_return).toNat}"
  | .error e => s!"error {repr e}"
  | .ok (s, _) => s!"Ok {slot0Of s}"

end RatsolTest.Owner
