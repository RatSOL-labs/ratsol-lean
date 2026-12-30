import Lean.Data.Json
import Ratsol.Abi.Types
import Ratsol.Math.Signed
import Ratsol.Solc.Artifacts

/-!
# The result of a verification

What `ratsol-core` reports about one contract and one specification, and its JSON form, version 1 of
the schema in `schema/verify-result.v1.schema.json` (described in `schema/README.md`).

The status is one of:

- `PROVED`: the Lean kernel accepted the theorem `Ratsol.Spec.Verified` for the contract's Yul and
  the specification and, if the specification has an invariant, the theorem
  `Ratsol.Spec.DeploymentEstablishes` for the contract's deployment, and the proofs depend on the
  standard axioms only;
- `DISPROVED`: the theorem was not proved, and for a function of the specification, a call was
  replayed on the semantics (`Ratsol.Replay.replay`) and found to break the function's statement: a
  counterexample;
- `UNKNOWN`: the theorem was neither proved nor disproved, which says nothing either way about the
  contract;
- `UNSUPPORTED`: the contract or its Yul is outside the supported subset;
- `ERROR`: the input cannot be verified as given.
-/

namespace Ratsol.Verify

open Lean (Json)

inductive Status where
  | proved
  | disproved
  | unknown
  | unsupported
  | error
  deriving DecidableEq, Repr

def Status.name : Status → String
  | .proved => "PROVED"
  | .disproved => "DISPROVED"
  | .unknown => "UNKNOWN"
  | .unsupported => "UNSUPPORTED"
  | .error => "ERROR"

/-- A half of a function's statement that is not proved, with the goals left open on it. -/
structure OpenHalf where
  requirement : String
  goals : List String
  /-- For each goal, why the solver did not close it, if it was tried. Only the reason of the result
      reports it. -/
  solver : List (Option String) := []
  deriving DecidableEq, Repr

/-- A word of the storage before the call of a counterexample. -/
structure StorageWord where
  /-- The slot of the word, or of the mapping whose entry it is. -/
  slot : Nat
  /-- The key, for a mapping entry. -/
  key : Option Nat := none
  /-- How many slots after the first of the entry the word is, for an entry that is a struct. -/
  offset : Nat := 0
  word : Nat
  deriving DecidableEq, Repr

/-- A call on which a function breaks its statement, as the replay found. -/
structure Counterexample where
  /-- The half of the statement the call breaks, as `requirement` of an open half says it. -/
  requirement : String
  /-- How the call breaks it. -/
  violation : String
  caller : Nat
  value : Nat
  /-- The arguments, with their names and types. -/
  args : List (String × Ratsol.Abi.SolType × Nat)
  /-- The words of the storage before the call; every other slot holds 0. -/
  storage : List StorageWord
  /-- The other values a `forall` over a large type was tried on, besides the caller, the
      arguments and the keys in `storage`. -/
  witnesses : List Nat := []
  /-- The revert data, if the call reverted, in lowercase hexadecimal with `0x`. -/
  revertData : Option String := none
  /-- The ghost variables' values before the call, with their names. -/
  ghosts : List (String × Int) := []
  /-- The calldata, for a call to `receive` or `fallback`, in lowercase hexadecimal with `0x`. -/
  calldata : Option String := none
  /-- The contract's address, if its code or the specification reads it. -/
  self : Option Nat := none
  /-- The values of the contract's immutables, with their names and types. -/
  immutables : List (String × Ratsol.Abi.SolType × Nat) := []
  deriving DecidableEq, Repr

/-- The result of the proof of one function of the specification. -/
structure FunctionResult where
  signature : String
  /-- `proved`, `open` or `notTried`. -/
  status : String
  opens : List OpenHalf := []
  error : Option String := none
  /-- A call that breaks the function's statement, for an `open` function. -/
  counterexample : Option Counterexample := none
  deriving DecidableEq, Repr

/-- Hashes of what was verified, in lowercase hexadecimal. -/
structure Hashes where
  /-- SHA-256 of the specification's bytes. -/
  specification : Option String := none
  /-- SHA-256 of the UTF-8 bytes of the Yul text. -/
  yul : Option String := none
  /-- keccak256 of the creation bytecode. -/
  creationBytecode : Option String := none
  /-- keccak256 of the runtime bytecode. -/
  runtimeBytecode : Option String := none
  deriving DecidableEq, Repr

/-- The theorem Lean checked, and the axioms its proof depends on. -/
structure TheoremResult where
  name : String
  statement : String
  axioms : List String
  deriving DecidableEq, Repr

/-- The result of the proof that the deployment establishes the invariant. -/
structure DeploymentResult where
  /-- `proved`, `open`, or `notTried` if a constructor parameter is outside the supported subset. -/
  status : String
  /-- The parts of the statement that are not proved, with the goals left open on them. -/
  opens : List OpenHalf := []
  /-- The error the proof stopped with, or why it was not tried. -/
  error : Option String := none
  /-- `none` if there is no theorem, or Lean did not report its axioms. -/
  theoremResult : Option TheoremResult := none
  deriving DecidableEq, Repr

structure Result where
  status : Status
  /-- Why the status is not `PROVED`; `none` exactly when it is. -/
  reason : Option String
  /-- Source unit and name of the contract. -/
  contract : Option (String × String) := none
  compiler : Option Ratsol.Solc.Compiler := none
  hashes : Hashes := {}
  theoremResult : Option TheoremResult := none
  functions : List FunctionResult := []
  /-- `none` if the specification has no invariant, or Lean did not report on the deployment. -/
  deployment : Option DeploymentResult := none

/-- What every result relies on about the deployment, with or without an invariant. -/
def returnsRuntimeCode : String :=
  "That the creation code returns the runtime bytecode, with the values of the immutables in it, so that the \
    deployed code is the code this result is about. ratsol-core refuses a constructor that can return other \
    code from inline assembly, but there is no theorem about it."

/-- What a `PROVED` result relies on without proof. -/
def trusted : List String := [
  "The specification, which a person must review and approve; it is identified by its hash.",
  "The Yul and EVM semantics of the EVMYulLean fork ratsol-lean pins (RatSOL-labs/EVMYulLean, tag \
    ratsol-v0.7).",
  "The Yul parser and the translation of the specification into theorems, both in Lean.",
  "ABI encoding and storage layout rules in Lean, cross-checked with the selectors and the storage \
    layout solc reported.",
  "ratsol-core, compiled Lean code, which reads solc's output, writes the Yul text and the \
    specification byte for byte to the files the theorem reads, builds the contract's interface \
    from solc's output, and reads Lean's messages into this result.",
  "The Lean kernel and the axioms listed under theorem.axioms.",
  "keccak256 does not collide on the storage slots of the mapping keys a function's theorem names, and \
    the slots of two structs in a mapping do not overlap; this is a hypothesis of the theorem, not an axiom.",
  "Gas is not modelled: the result says nothing about running out of gas.",
  "solc's translation of the verified Yul into bytecode, optimizer included.",
  "That the Yul and the bytecode come from the same solc run, which ratsol-cli makes.",
  returnsRuntimeCode]

/-- What a `PROVED` result relies on besides `trusted` if the specification has an invariant. -/
def trustedDeployment : List String := [
  "ratsol-core also reads the creation and runtime bytecode and the types of the constructor's \
    parameters from solc's output, for the theorem about the deployment.",
  "The theorem about the deployment has the same hypothesis on keccak256, for the slots of every \
    address's entry, and the axioms it depends on are listed under deployment.theorem.axioms. It is about \
    the storage the creation code leaves and the values of the immutables it sets, not about the code it \
    returns."]

/-- What a `DISPROVED` result relies on without proof. -/
def trustedDisproved : List String := [
  "The specification, which a person must review and approve; it is identified by its hash.",
  "The Yul and EVM semantics of the EVMYulLean fork ratsol-lean pins (RatSOL-labs/EVMYulLean, tag \
    ratsol-v0.7), including its keccak256, which computes the slots of mapping entries.",
  "The Yul parser and the translation of the specification into theorems, both in Lean.",
  "ABI encoding and storage layout rules in Lean, cross-checked with the selectors and the storage \
    layout solc reported.",
  "ratsol-core, compiled Lean code, which reads solc's output and builds the contract's interface \
    from it, and replays the counterexample: it runs the call on the semantics and evaluates the \
    specification on it. Lean proves that a call this replay finds in violation refutes the \
    function's statement (Ratsol.Replay.replay_violated); the compiled code is trusted to compute \
    the replay as defined. The solver that proposed the call is not trusted.",
  "The Lean kernel, which checked Ratsol.Replay.replay_violated when ratsol-lean was built.",
  "keccak256 does not collide on the storage slots of the mapping keys a function's theorem names, and \
    the slots of two structs in a mapping do not overlap: the counterexample refutes the function's \
    statement and the theorem as long as this holds (the \
    value of a sum over a mapping, as the replay computes it, relies on it too).",
  "Gas is not modelled: the call may need more gas than a transaction can give.",
  "solc's translation of the verified Yul into bytecode, optimizer included.",
  "That the Yul and the bytecode come from the same solc run, which ratsol-cli makes.",
  returnsRuntimeCode]

/-- `null` or the value. -/
def optJson {α : Type} (f : α → Json) : Option α → Json
  | none => .null
  | some a => f a

def OpenHalf.toJson (h : OpenHalf) : Json :=
  .mkObj [("requirement", h.requirement), ("goals", .arr (h.goals.map Json.str).toArray)]

/-- The number `n`, of `size` bytes, as `0x` and all its lowercase hexadecimal digits. -/
def bytesHex (size n : Nat) : String :=
  let digits := Nat.toDigits 16 n
  "0x" ++ String.ofList (List.replicate (2 * size - digits.length) '0' ++ digits)

/-- An address as `0x` and 40 lowercase hexadecimal digits. -/
def addressHex (n : Nat) : String := bytesHex 20 n

/-- A value of type `t`: an address and a `bytesN` in hexadecimal, with all their digits, a `bool` as
    `true` or `false`, an integer in decimal, with a minus sign if it is negative. -/
def valueText (t : Ratsol.Abi.SolType) (n : Nat) : String :=
  match t, n with
  | .address, n => addressHex n
  | .fixedBytes size, n => bytesHex size n
  | .bool, 0 => "false"
  | .bool, 1 => "true"
  | .int bits, n => toString (Ratsol.Math.signedValue bits n)
  | _, n => toString n

def StorageWord.toJson (w : StorageWord) : Json :=
  match w.key with
  | none => .mkObj [("slot", toString w.slot), ("word", toString w.word)]
  | some k =>
    -- only for a struct of several slots
    let offset : List (String × Json) := if w.offset = 0 then [] else [("offset", toString w.offset)]
    .mkObj ([("mapping", Json.str (toString w.slot)), ("key", toString k)] ++ offset ++
      [("word", Json.str (toString w.word))])

def Counterexample.toJson (c : Counterexample) : Json :=
  let values (vs : List (String × Ratsol.Abi.SolType × Nat)) : Json :=
    .arr (vs.map fun (n, t, v) =>
      Json.mkObj [("name", n), ("type", t.name), ("value", valueText t v)]).toArray
  -- only for a contract that has them
  let deployed : List (String × Json) :=
    (c.self.map fun a => ("address", Json.str (addressHex a))).toList ++
      if c.immutables.isEmpty then [] else [("immutables", values c.immutables)]
  let call : List (String × Json) := [("requirement", c.requirement), ("violation", c.violation),
    ("caller", addressHex c.caller), ("value", toString c.value),
    ("args", values c.args),
    ("storage", .arr (c.storage.map StorageWord.toJson).toArray),
    ("witnesses", .arr (c.witnesses.map fun w => Json.str (toString w)).toArray),
    ("revertData", optJson .str c.revertData),
    ("ghosts", .arr (c.ghosts.map fun (n, v) =>
      Json.mkObj [("name", n), ("value", toString v)]).toArray),
    ("calldata", optJson .str c.calldata)]
  .mkObj (call ++ deployed)

def FunctionResult.toJson (f : FunctionResult) : Json :=
  .mkObj [("signature", f.signature), ("status", f.status),
    ("open", .arr (f.opens.map OpenHalf.toJson).toArray), ("error", optJson .str f.error),
    ("counterexample", optJson Counterexample.toJson f.counterexample)]

def TheoremResult.toJson (t : TheoremResult) : Json :=
  .mkObj [("name", t.name), ("statement", t.statement),
    ("axioms", .arr (t.axioms.map Json.str).toArray)]

def DeploymentResult.toJson (d : DeploymentResult) : Json :=
  .mkObj [("status", d.status), ("open", .arr (d.opens.map OpenHalf.toJson).toArray),
    ("error", optJson .str d.error), ("theorem", optJson TheoremResult.toJson d.theoremResult)]

/-- What the result relies on without proof. -/
def Result.trusted (r : Result) : List String :=
  if r.status == .disproved then trustedDisproved
  else Verify.trusted ++ if r.deployment.isSome then trustedDeployment else []

def Result.toJson (r : Result) : Json :=
  let hash (alg : String) : Option String → Json := optJson fun h => .mkObj [(alg, h)]
  .mkObj [
    ("schemaVersion", (1 : Nat)),
    ("status", r.status.name),
    ("reason", optJson .str r.reason),
    ("contract", optJson (fun (s, n) => .mkObj [("source", s), ("name", n)]) r.contract),
    ("compiler", optJson (fun c => .mkObj [("version", c.version), ("viaIR", c.viaIR),
      ("evmVersion", c.evmVersion),
      ("optimizer", .mkObj [("enabled", c.optimizerEnabled), ("runs", c.optimizerRuns)])])
      r.compiler),
    ("hashes", .mkObj [("specification", hash "sha256" r.hashes.specification),
      ("yul", hash "sha256" r.hashes.yul),
      ("creationBytecode", hash "keccak256" r.hashes.creationBytecode),
      ("runtimeBytecode", hash "keccak256" r.hashes.runtimeBytecode)]),
    ("theorem", optJson TheoremResult.toJson r.theoremResult),
    ("functions", .arr (r.functions.map FunctionResult.toJson).toArray),
    ("deployment", optJson DeploymentResult.toJson r.deployment),
    ("trusted", .arr (r.trusted.map Json.str).toArray)]

/-- The open halves and the error in the JSON object `vc_meets` or `vc_deployment` logs. -/
def readOpens (j : Json) : Except String (List OpenHalf × Option String) := do
  let opens ← (← (← j.getObjVal? "open").getArr?).toList.mapM fun h => do
    let goals ← (← (← h.getObjVal? "goals").getArr?).toList.mapM (·.getStr?)
    let solver ← match h.getObjVal? "solver" with
      | .error _ => pure []
      | .ok s => (← s.getArr?).toList.mapM fun n => match n with
        | .null => pure none
        | n => some <$> n.getStr?
    return { requirement := ← (← h.getObjVal? "requirement").getStr?, goals, solver : OpenHalf }
  let error ← match j.getObjVal? "error" with
    | .ok .null | .error _ => pure none
    | .ok e => some <$> e.getStr?
  return (opens, error)

/-- A function's result from the JSON object `vc_meets` logs (`ratsol.vc.jsonReport`). -/
def FunctionResult.fromJson? (j : Json) : Except String FunctionResult := do
  let signature ← (← j.getObjVal? "signature").getStr?
  let status ← (← j.getObjVal? "status").getStr?
  let (opens, error) ← readOpens j
  return { signature, status, opens, error }

/-- The deployment's result from the JSON object `vc_deployment` logs, without the theorem. -/
def DeploymentResult.fromJson? (j : Json) : Except String DeploymentResult := do
  let status ← (← j.getObjVal? "status").getStr?
  let (opens, error) ← readOpens j
  return { status, opens, error }

end Ratsol.Verify
