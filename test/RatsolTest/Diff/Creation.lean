import RatsolTest.Diff.Case
import Ratsol.Yul.Deploy
import Ratsol.Yul.Elab

/-!
# Differential cases: creation code

A `CreationCase` is a Yul object `C` with one nested object `C_deployed`, the shape of `solc`'s
output, and one deployment of it: constructor arguments, caller and value. Creation code reads its
own bytes (`codesize`, `codecopy`, `datasize`, `dataoffset`, `datacopy`), so the Lean side needs the
bytecode `solc` assembles. The test therefore runs in two steps: `lake exe yulDiff objects` prints
the objects, `difftest/compile_objects.py` compiles them, and `lake exe yulDiff COMPILED` runs each
deployment with those bytes (`Ratsol.Yul.deployStateWith`, data objects from
`Ratsol.Yul.creationObjects`) before the EVM deploys the same bytecode.

A case may also call the contract it deployed, once: Lean runs the runtime code on the storage and the
immutables the deployment left. This is how `setimmutable` and `loadimmutable` are compared: the
interpreter records the values, the EVM has them in the code it runs.

The EVM deploys at an address of its choosing, Lean at `contractAddr`, so a case with `address()` may
compare it with other words, but not store or return it.
-/

namespace RatsolTest.Diff

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Yul Lean

structure CreationCase where
  name : String
  /-- The code block of object `C`: the creation code. -/
  creation : String
  /-- The code block of object `C_deployed`: the runtime code it deploys. -/
  runtime : String := "{ sstore(0, 1) }"
  /-- The ABI-encoded constructor arguments, appended to the creation bytecode. -/
  args : ByteArray := .empty
  caller : Nat := 0xCA11E2
  value : Nat := 0
  /-- The calldata of a call of the deployed contract, from the same caller, without value. The
      deployed code is not compared then: it has the immutables' values, which Lean keeps apart. -/
  call : Option ByteArray := none

namespace CreationCase

def runtimeText (c : CreationCase) : String :=
  "object \"C_deployed\" {\n code " ++ c.runtime ++ "\n}\n"

def yulText (c : CreationCase) : String :=
  "object \"C\" {\n code " ++ c.creation ++ "\n" ++ c.runtimeText ++ "}\n"

/-- The object and its nested object, for `difftest/compile_objects.py`. -/
def objectJson (c : CreationCase) : Json :=
  Json.mkObj [("name", c.name), ("yul", c.yulText), ("runtimeYul", c.runtimeText)]

/-- The deployment on EVMYulLean, given the creation and runtime bytecode `solc` assembled. -/
def run (c : CreationCase) (creation runtime : ByteArray) :
    Except String (Except Yul.Exception (Yul.State × List Ast.Literal)) := do
  let code ← readCreation c.yulText
  let objects ← creationObjects "C" "C_deployed" creation runtime
  return callDispatcher DiffCase.fuel .none
    (deployStateWith code (creation ++ c.args) objects (AccountAddress.ofUInt256 (.ofNat c.caller))
      (.ofNat c.value))

/-- The call of the contract that the deployment with the outcome `deployed` left. -/
def runCall (c : CreationCase) (calldata : ByteArray)
    (deployed : Except Yul.Exception (Yul.State × List Ast.Literal)) :
    Except String (Except Yul.Exception (Yul.State × List Ast.Literal)) := do
  let code ← readRuntime c.yulText
  let some storage := storageAfter deployed | throw "the deployment failed"
  return callDispatcher DiffCase.fuel .none
    (txStateWith code storage (AccountAddress.ofUInt256 (.ofNat c.caller)) (.ofNat 0) calldata
      (immutables := immutablesAfter deployed))

/-- The case for `difftest/gen.py`: the bytecode, the deployment, the call of the deployed contract, if
    any, and EVMYulLean's outcome of the last of them. -/
def toJson (c : CreationCase) (creation runtime : ByteArray) : Json :=
  let lean : Json := match c.run creation runtime with
    | .ok r =>
      match c.call.map (c.runCall · r) with
      | none | some (.ok _) => outcomeJson r
      | some (.error e) => Json.mkObj [("status", s!"error: {e}")]
    | .error e => Json.mkObj [("status", s!"error: {e}")]
  -- the outcome of the call, if the deployment did not fail
  let call : List (String × Json) := match c.call, c.run creation runtime with
    | some data, .ok r => match c.runCall data r with
      | .ok r => [("call", hexBytes data), ("leanCall", outcomeJson r)]
      | .error _ => []
    | _, _ => []
  let deployment : List (String × Json) :=
    [ ("name", c.name)
    , ("kind", "deploy")
    , ("creation", hexBytes creation)
    , ("args", hexBytes c.args)
    , ("caller", hexNat c.caller)
    , ("value", hexNat c.value)
    , ("lean", lean) ]
  Json.mkObj (deployment ++ call)

end CreationCase

namespace Creation

/-- The constructor code `solc` emits for one `uint256` argument (`Tally`, `Token`): the arguments
    are the code's bytes after the creation bytecode. -/
def readOneArg : String :=
  "let programSize := datasize(\"C\")
    let argSize := sub(codesize(), programSize)
    codecopy(128, programSize, argSize)
    if slt(argSize, 32) { revert(0, 0) }"

/-- Copy the runtime object to memory at 0 and return it, as `solc` ends creation code. -/
def returnRuntime : String :=
  "let n := datasize(\"C_deployed\")
    datacopy(0, dataoffset(\"C_deployed\"), n)
    return(0, n)"

/-- `returnRuntime` with immutables, each given by its name and an expression for its value. -/
def returnImmutables (values : List (String × String)) : String :=
  "let n := datasize(\"C_deployed\")
    datacopy(0, dataoffset(\"C_deployed\"), n) " ++
    " ".intercalate (values.map fun (name, v) => s!"setimmutable(0, \"{name}\", {v})") ++
    " return(0, n)"

def word (n : Nat) : ByteArray := (UInt256.ofNat n).toByteArray

def cases : List CreationCase := [
  { name := "deployStoresCaller"
    creation := "{ sstore(0, caller()) " ++ returnRuntime ++ " }" },
  { name := "deployReadsArgument"
    creation := "{ " ++ readOneArg ++ " sstore(2, mload(128)) " ++ returnRuntime ++ " }"
    args := word 42 },
  { name := "deployMissingArgumentReverts"
    creation := "{ " ++ readOneArg ++ " sstore(2, mload(128)) " ++ returnRuntime ++ " }"
    args := ⟨#[1, 2, 3]⟩ },
  { name := "deploySizesAndOffsets"
    creation := "{ sstore(0, codesize()) sstore(1, datasize(\"C\")) sstore(2, datasize(\"C_deployed\"))
      sstore(3, dataoffset(\"C_deployed\")) sstore(4, dataoffset(\"C\")) " ++ returnRuntime ++ " }"
    args := word 7 ++ word 8 },
  { name := "deployCodecopyPastEnd"
    creation := "{ codecopy(0, sub(codesize(), 4), 32) sstore(0, mload(0))
      codecopy(32, add(codesize(), 100), 32) sstore(1, add(mload(32), 1)) " ++ returnRuntime ++ " }"
    args := ⟨#[0xde, 0xad, 0xbe, 0xef]⟩ },
  { name := "deployPartOfRuntime"
    creation := "{ datacopy(0, add(dataoffset(\"C_deployed\"), 1), 3) return(0, 3) }"
    runtime := "{ sstore(0x0102, 0x0304) }" },
  { name := "deployPayable"
    creation := "{ sstore(0, callvalue()) " ++ returnRuntime ++ " }"
    value := 5 },
  { name := "deployRevertsWithData"
    creation := "{ if callvalue() { mstore(0, 0x1234) revert(30, 2) } " ++ returnRuntime ++ " }"
    value := 1 },
  { name := "deployInvalidReverts"
    creation := "{ sstore(0, 1) if callvalue() { invalid() } " ++ returnRuntime ++ " }"
    value := 1 },
  { name := "deploySetsImmutables"
    creation := "{ " ++ readOneArg ++ " let a := mload(128) " ++ returnImmutables
      [("3", "address()"), ("5", "a"), ("7", "not(4)"), ("9", "0")] ++ " }"
    runtime := "{ mstore(0, eq(loadimmutable(\"3\"), address())) mstore(32, loadimmutable(\"5\"))
      mstore(64, signextend(2, loadimmutable(\"7\"))) mstore(96, loadimmutable(\"9\"))
      sstore(1, loadimmutable(\"5\")) return(0, 128) }"
    args := word (2 ^ 255 + 42)
    call := some .empty },
  -- one immutable read in several places, and calldata next to it
  { name := "deployReadsImmutableTwice"
    creation := "{ sstore(0, 9) " ++ returnImmutables [("21", "caller()")] ++ " }"
    runtime := "{ sstore(1, eq(caller(), loadimmutable(\"21\")))
      sstore(sload(0), add(calldataload(0), loadimmutable(\"21\"))) }"
    call := some (word 5) },
  -- one statement that runs twice: the last value counts
  { name := "deploySetsImmutableAgain"
    creation := "{ let n := datasize(\"C_deployed\") datacopy(0, dataoffset(\"C_deployed\"), n)
      let i := 0 for { } lt(i, 2) { i := add(i, 1) } { setimmutable(0, \"3\", add(i, 7)) }
      return(0, n) }"
    runtime := "{ mstore(0, loadimmutable(\"3\")) revert(0, 32) }"
    call := some .empty },
  -- The code takes the runtime object's offset: if nothing does, the assembler leaves the object
  -- out, it is not at the end of the creation bytecode, and `creationObjects` refuses the case.
  { name := "deployStopIsEmptyCode"
    creation := "{ sstore(0, dataoffset(\"C_deployed\")) stop() }" }
]

end Creation

end RatsolTest.Diff
