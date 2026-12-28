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
suffix; this is checked, and anything else is an error. An object's name is a word there, whatever
its length (`nameWord`), and two objects with the same word are an error too. `solcObjects` takes
the two names from `solc`'s `irOptimized` output.

After a deployment, the account holds the runtime bytecode the creation code returned. The calls
that follow run the runtime contract `readRuntime` reads from the same `irOptimized` output
(`txStateWith`) on the storage the constructor left. That the AST is the meaning of those bytes is
not proved here: the creation code is checked to return exactly the runtime bytecode `solc`
reported, and the runtime AST is what `solc` reported for the same compilation.

The immutables are the exception: the constructor computes their values, and on the EVM the deployed
code holds them in place of the zeros in the runtime bytecode. Here the creation code returns the
bytecode with the zeros and leaves the values next to it, by name (`immutablesAfter`); the calls that
follow have to be given them (`txStateWith`).
-/

namespace Ratsol.Yul

open EvmYul EvmYul.Yul EvmYul.Yul.Ast

/-- The word `datasize` and `dataoffset` receive for the object `name` (see `Lower.objectWord`). -/
def nameWord (name : String) : UInt256 := .ofNat (Lower.objectWord name)

/-- The data objects of creation code compiled with one runtime object: the creation object
    `creationName` is the whole creation bytecode `creation`, and the runtime object `runtimeName`
    is `runtime`, which must be a suffix of `creation`. The two names must have different words, so
    that a lookup cannot find the wrong object. -/
def creationObjects (creationName runtimeName : String) (creation runtime : ByteArray) :
    Except String (List DataObject) := do
  let offset := creation.size - runtime.size
  unless runtime.size ≤ creation.size && creation.extract offset creation.size == runtime do
    .error "the runtime bytecode is not at the end of the creation bytecode"
  if nameWord creationName = nameWord runtimeName then
    .error s!"the object names \"{creationName}\" and \"{runtimeName}\" have the same word"
  return [ ⟨nameWord creationName, ⟨0⟩, .ofNat creation.size⟩
         , ⟨nameWord runtimeName, .ofNat offset, .ofNat runtime.size⟩ ]

/-- The data objects of a contract `solc` compiled: `yul` is its `irOptimized` output, which names
    the creation object and the runtime object nested in it, and `creation` and `runtime` are the
    creation and runtime bytecode of the same compilation (see `creationObjects`). -/
def solcObjects (yul : String) (creation runtime : ByteArray) : Except String (List DataObject) := do
  let o ← readObject yul
  creationObjects o.name (← o.deployed).name creation runtime

/-- The names of the creation object and of the runtime object in `solc`'s `irOptimized` output. -/
def objectNames (yul : String) : Except String (String × String) := do
  let o ← readObject yul
  return (o.name, (← o.deployed).name)

/-- `creationObjects` from its parts: the words of the two names, the sizes of the bytecode, and
    the runtime bytecode as the bytes of the creation bytecode from `offset` on. -/
theorem creationObjects_eq {creationName runtimeName : String} {creation runtime : ByteArray}
    {creationWord runtimeWord : UInt256} {size offset runtimeSize : Nat}
    (hcreation : nameWord creationName = creationWord)
    (hruntime : nameWord runtimeName = runtimeWord) (hne : creationWord ≠ runtimeWord)
    (hsize : creation.size = size) (hruntimeSize : runtime.size = runtimeSize)
    (hoffset : offset + runtimeSize = size) (hextract : creation.extract offset size = runtime) :
    creationObjects creationName runtimeName creation runtime
      = .ok [⟨creationWord, .ofNat 0, .ofNat size⟩,
          ⟨runtimeWord, .ofNat offset, .ofNat runtimeSize⟩] := by
  have hsub : size - runtimeSize = offset := by omega
  have hle : runtimeSize ≤ size := by omega
  unfold creationObjects
  simp only [hsize, hruntimeSize, hsub, hextract, hle, decide_true, beq_self_eq_true, hcreation,
    hruntime, hne]
  rfl

/-- `solcObjects` from its parts, each of which the kernel can check on its own: evaluating
    `solcObjects` at once compares the runtime bytecode byte by byte inside `creationObjects`, which
    takes far more memory. -/
theorem solcObjects_eq {yul creationName runtimeName : String} {creation runtime : ByteArray}
    {objects : List DataObject} (hnames : objectNames yul = .ok (creationName, runtimeName))
    (hobjects : creationObjects creationName runtimeName creation runtime = .ok objects) :
    solcObjects yul creation runtime = .ok objects := by
  unfold objectNames at hnames
  unfold solcObjects
  cases hr : readObject yul with
  | error e => rw [hr] at hnames; cases hnames
  | ok o =>
    rw [hr] at hnames
    cases hd : o.deployed with
    | error e => simp [hd, bind, Except.bind] at hnames
    | ok d =>
      simp only [hd, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hnames
      simp only [bind, Except.bind, hd, hnames.1, hnames.2]
      exact hobjects

/-- A deployment of the creation code `code` at `self`, whose storage starts empty: `caller`
    sends `value` wei, the code sees the bytes `bytes` (the creation bytecode followed by the
    constructor arguments) and the data objects `objects`. There is no calldata. -/
def deployStateWith (code : YulContract) (bytes : ByteArray) (objects : List DataObject)
    (caller : AccountAddress) (value : UInt256) (self : AccountAddress := contractAddr) : State :=
  let account : Account .Yul :=
    { code := code
    , balance := ⟨0⟩
    , nonce := ⟨0⟩
    , storage := ∅
    , tstorage := ∅ }
  let shared : SharedState .Yul :=
    { accountMap := RBTree.RBMap.insert ∅ self account
    , σ₀ := ∅
    , totalGasUsedInBlock := 0
    , transactionReceipts := #[]
    , substate := Inhabited.default
    , executionEnv :=
        { calldata := .empty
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
