import Ratsol.Yul.Harness
import Ratsol.Yul.Lower

/-!
# Deploying a contract

A deployment runs the contract's creation code (`Ratsol.Yul.readCreation`) once, at
`contractAddr`, with empty storage: the constructor writes the initial storage, and what the code
returns is the runtime bytecode the account will hold.

Creation code reads its own bytes. `codesize()` and `codecopy` see the creation bytecode followed by
the ABI-encoded constructor arguments, and `datasize(name)` and `dataoffset(name)` locate the
objects `solc`'s assembler placed in that bytecode. The Yul AST has no bytes, so the semantics takes
both from the execution environment (`ExecutionEnv.codeBytes` and `ExecutionEnv.dataObjects`), and
`deployStateWith` fills them in.

The numbers come from `solc`, not from Lean: `creationObjects` derives them from the creation and
runtime bytecode of the same compilation. `solc` places the runtime object at the end of the creation
bytecode, so the creation object spans the whole creation bytecode and the runtime object is its
suffix; this is checked, and anything else is an error. `solcObjects` takes the two names from
`solc`'s `irOptimized` output.

After a deployment, the account holds the runtime bytecode the creation code returned. The calls
that follow run the runtime contract `readRuntime` reads from the same `irOptimized` output
(`txStateWith`) on the storage the constructor left. That the AST is the meaning of those bytes is
not proved here: the creation code is checked to return exactly the runtime bytecode `solc`
reported, and the runtime AST is what `solc` reported for the same compilation.
-/

namespace Ratsol.Yul

open EvmYul EvmYul.Yul EvmYul.Yul.Ast

/-- The word a Yul string literal with the text `name` denotes: its UTF-8 bytes, left-aligned
    (at most 32 bytes), which is how `datasize` and `dataoffset` receive an object's name. -/
def nameWord (name : String) : Except String UInt256 :=
  match Lower.leftAligned name.toUTF8.toList with
  | .ok n => .ok (.ofNat n)
  | .error _ => .error s!"object name \"{name}\" has more than 32 bytes"

/-- The data objects of creation code compiled with one runtime object: the creation object
    `creationName` is the whole creation bytecode `creation`, and the runtime object `runtimeName`
    is `runtime`, which must be a suffix of `creation`. -/
def creationObjects (creationName runtimeName : String) (creation runtime : ByteArray) :
    Except String (List DataObject) := do
  let offset := creation.size - runtime.size
  unless runtime.size ≤ creation.size && creation.extract offset creation.size == runtime do
    .error "the runtime bytecode is not at the end of the creation bytecode"
  return [ ⟨← nameWord creationName, ⟨0⟩, .ofNat creation.size⟩
         , ⟨← nameWord runtimeName, .ofNat offset, .ofNat runtime.size⟩ ]

/-- The data objects of a contract `solc` compiled: `yul` is its `irOptimized` output, which names
    the creation object and the runtime object nested in it, and `creation` and `runtime` are the
    creation and runtime bytecode of the same compilation (see `creationObjects`). -/
def solcObjects (yul : String) (creation runtime : ByteArray) : Except String (List DataObject) := do
  let o ← readObject yul
  creationObjects o.name (← o.deployed).name creation runtime

/-- A deployment of the creation code `code` at `contractAddr`, whose storage starts empty: `caller`
    sends `value` wei, the code sees the bytes `bytes` (the creation bytecode followed by the
    constructor arguments) and the data objects `objects`. There is no calldata. -/
def deployStateWith (code : YulContract) (bytes : ByteArray) (objects : List DataObject)
    (caller : AccountAddress) (value : UInt256) : State :=
  let account : Account .Yul :=
    { code := code
    , balance := ⟨0⟩
    , nonce := ⟨0⟩
    , storage := ∅
    , tstorage := ∅ }
  let shared : SharedState .Yul :=
    { accountMap := RBTree.RBMap.insert ∅ contractAddr account
    , σ₀ := ∅
    , totalGasUsedInBlock := 0
    , transactionReceipts := #[]
    , substate := Inhabited.default
    , executionEnv :=
        { calldata := .empty
        , code := code
        , codeOwner := contractAddr
        , source := caller
        , weiValue := value
        , sender := caller
        , gasPrice := 0
        , header := (Inhabited.default : BlockHeader)
        , depth := 0
        , perm := true
        , blobVersionedHashes := []
        , codeBytes := bytes
        , dataObjects := objects }
    , blocks := ∅
    , genesisBlockHeader := Inhabited.default
    , createdAccounts := ∅
    , gasAvailable := ⟨0⟩
    , activeWords := ⟨0⟩
    , memory := ByteArray.mk #[]
    , returnData := ByteArray.mk #[]
    , H_return := ByteArray.mk #[] }
  .Ok shared ∅

/-- The ABI encoding of constructor arguments of value types: one 32-byte word each, in order. -/
def abiWords (args : List Nat) : ByteArray :=
  args.foldr (fun x b => (UInt256.ofNat x).toByteArray ++ b) .empty

@[simp] theorem abiWords_nil : abiWords [] = .empty := rfl

theorem abiWords_cons (x : Nat) (xs : List Nat) :
    abiWords (x :: xs) = (UInt256.ofNat x).toByteArray ++ abiWords xs := rfl

/-- The code a deployment leaves at the address: what the creation code returned (`return`, or
    nothing after `stop()` or the end of the code); `none` if it failed. -/
def deployedCode : Except EvmYul.Yul.Exception (EvmYul.Yul.State × List EvmYul.Literal) →
    Option ByteArray
  | .error (.YulHalt s _) => some s.toSharedState.H_return
  | .ok _ => some .empty
  | _ => none

end Ratsol.Yul
