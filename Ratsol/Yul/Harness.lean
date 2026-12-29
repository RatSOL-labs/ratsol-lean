import EvmYul.Yul.Interpreter

/-!
# A transaction against one contract

`txStateWith` builds the Yul state for one call: a single account at `contractAddr` holding the
contract's code and storage, a caller, a value and calldata. Everything else is default. The proofs
run `callDispatcher` on this state, so the storage, the caller, the value and the calldata can all be
symbolic. `callReverted`, `revertData`, `returnData`, `storageAfter`, `slotAfter` and `logsAfter` read the outcome
of such a call.

Two parts of a call depend on how the contract was deployed: its address, and the values of its
immutables, which are a part of its code. Both are optional parameters: without them, the contract
lives at `contractAddr` and every immutable is 0. A theorem about code that reads either one has to
quantify over it (`Ratsol.Spec.Statement`).
-/

namespace Ratsol.Yul

open EvmYul EvmYul.Yul EvmYul.Yul.Ast

/-- The address the contract under test lives at, unless another one is given. -/
def contractAddr : AccountAddress := AccountAddress.ofUInt256 (.ofNat 0xC0DE)

/-- One transaction against the contract at `self`, whose storage is `storage` and whose immutables
    have the values `immutables`, by name: `caller` calls it with `value` wei and `calldata`.
    Everything else in the state is default. -/
def txStateWith (code : YulContract) (storage : Storage) (caller : AccountAddress) (value : UInt256)
    (calldata : ByteArray) (self : AccountAddress := contractAddr) (immutables : Storage := ∅) :
    State :=
  let account : Account .Yul :=
    { code := code
    , balance := ⟨0⟩
    , nonce := ⟨0⟩
    , storage := storage
    , tstorage := ∅ }
  let shared : SharedState .Yul :=
    { accountMap := RBTree.RBMap.insert ∅ self account
    , σ₀ := ∅
    , totalGasUsedInBlock := 0
    , transactionReceipts := #[]
    , substate := Inhabited.default
    , executionEnv :=
        { calldata := calldata
        , code := code
        , codeOwner := self
        , source := caller
        , weiValue := value
        , sender := caller
        , gasPrice := 0
        , header := (Inhabited.default : BlockHeader)
        , depth := 0
        , perm := true
        , blobVersionedHashes := []
        , immutables := immutables }
    , blocks := ∅
    , genesisBlockHeader := Inhabited.default
    , createdAccounts := ∅
    , gasAvailable := ⟨0⟩
    , activeWords := ⟨0⟩
    , memory := ByteArray.mk #[]
    , returnData := ByteArray.mk #[]
    , H_return := ByteArray.mk #[] }
  .Ok shared ∅

/-! ## Outcomes of a call -/

/-- `true` iff the call reverted: it ended in `revert` or in `invalid`. On the EVM both undo everything
the call did; `invalid` also uses up the call's gas, which the semantics does not model. `invalid` is
the only builtin that raises `InvalidInstruction`. No other exception counts as a revert: most are
limits of the semantics, such as running out of fuel, after which the EVM may go on. -/
def callReverted : Except EvmYul.Yul.Exception (EvmYul.Yul.State × List EvmYul.Literal) → Bool
  | .error (.Revert _) => true
  | .error .InvalidInstruction => true
  | _ => false

/-- The revert data, if the call reverted: the bytes `revert(p, s)` returned, or none after
`invalid`. -/
def revertData : Except EvmYul.Yul.Exception (EvmYul.Yul.State × List EvmYul.Literal) → Option ByteArray
  | .error (.Revert d) => some d
  | .error .InvalidInstruction => some .empty
  | _ => none

/-- The storage of the contract at `self` after the call, if it ended normally or with
`return`/`stop`; `none` if it failed. -/
def storageAfter (r : Except EvmYul.Yul.Exception (EvmYul.Yul.State × List EvmYul.Literal))
    (self : AccountAddress := contractAddr) : Option Storage :=
  match r with
  | .error (.YulHalt s _) => (s.toSharedState.accountMap.find? self).map (·.storage)
  | .ok (s, _) => (s.toSharedState.accountMap.find? self).map (·.storage)
  | _ => none

/-- The word in slot `k` after the call (0 if absent); `none` if the call failed. -/
def slotAfter (k : UInt256) (r : Except EvmYul.Yul.Exception (EvmYul.Yul.State × List EvmYul.Literal)) :
    Option UInt256 :=
  (storageAfter r).map fun st => (st.find? k).getD (.ofNat 0)

/-- The return data, if the call returned (`return` halts with `YulHalt`). -/
def returnData : Except EvmYul.Yul.Exception (EvmYul.Yul.State × List EvmYul.Literal) → Option ByteArray
  | .error (.YulHalt s _) => some s.toSharedState.H_return
  | _ => none

/-- The log of the call, the first entry first, if it ended normally or with `return`/`stop`; empty if it
    failed. The transaction is this one call, so nothing is in the log before it. -/
def logsAfter : Except EvmYul.Yul.Exception (EvmYul.Yul.State × List EvmYul.Literal) → List LogEntry
  | .error (.YulHalt s _) => s.toSharedState.substate.logSeries.toList
  | .ok (s, _) => s.toSharedState.substate.logSeries.toList
  | _ => []

/-- The values of the immutables the creation code set, by name, if the deployment ended normally or
    with `return`/`stop`; none of them if it failed. -/
def immutablesAfter : Except EvmYul.Yul.Exception (EvmYul.Yul.State × List EvmYul.Literal) → Storage
  | .error (.YulHalt s _) => s.toSharedState.executionEnv.immutables
  | .ok (s, _) => s.toSharedState.executionEnv.immutables
  | _ => ∅

end Ratsol.Yul
