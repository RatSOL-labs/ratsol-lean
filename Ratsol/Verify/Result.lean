import Lean.Data.Json
import Ratsol.Solc.Artifacts

/-!
# The result of a verification

What `ratsol-core` reports about one contract and one specification, and its JSON form, version 0 of
the schema in `schema/verify-result.v0.schema.json` (described in `schema/README.md`).

The status is one of:

- `PROVED`: the Lean kernel accepted the theorem `Ratsol.Spec.Verified` for the contract's Yul and
  the specification, and the proof depends on the standard axioms only;
- `UNKNOWN`: the theorem was not proved, which says nothing either way about the contract;
- `UNSUPPORTED`: the contract or its Yul is outside the supported subset;
- `ERROR`: the input cannot be verified as given.
-/

namespace Ratsol.Verify

open Lean (Json)

inductive Status where
  | proved
  | unknown
  | unsupported
  | error
  deriving DecidableEq, Repr

def Status.name : Status → String
  | .proved => "PROVED"
  | .unknown => "UNKNOWN"
  | .unsupported => "UNSUPPORTED"
  | .error => "ERROR"

/-- A half of a function's statement that is not proved, with the goals left open on it. -/
structure OpenHalf where
  requirement : String
  goals : List String
  deriving DecidableEq, Repr

/-- The result of the proof of one function of the specification. -/
structure FunctionResult where
  signature : String
  /-- `proved`, `open` or `notTried`. -/
  status : String
  opens : List OpenHalf := []
  error : Option String := none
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

/-- What a `PROVED` result relies on without proof. -/
def trusted : List String := [
  "The specification, which a person must review and approve; it is identified by its hash.",
  "The Yul and EVM semantics of the EVMYulLean fork ratsol-lean pins (RatSOL-labs/EVMYulLean, tag \
    ratsol-v0.5).",
  "The Yul parser and the translation of the specification into theorems, both in Lean.",
  "ABI encoding and storage layout rules in Lean, cross-checked with the selectors and the storage \
    layout solc reported.",
  "ratsol-core, compiled Lean code, which reads solc's output, writes the Yul text and the \
    specification byte for byte to the files the theorem reads, builds the contract's interface \
    from solc's output, and reads Lean's messages into this result.",
  "The Lean kernel and the axioms listed under theorem.axioms.",
  "keccak256 does not collide on the storage slots of the mapping keys a function's theorem names; \
    this is a hypothesis of the theorem, not an axiom.",
  "Gas is not modelled: the result says nothing about running out of gas.",
  "solc's translation of the verified Yul into bytecode, optimizer included.",
  "That the Yul and the bytecode come from the same solc run, which ratsol-cli makes."]

/-- `null` or the value. -/
def optJson {α : Type} (f : α → Json) : Option α → Json
  | none => .null
  | some a => f a

def OpenHalf.toJson (h : OpenHalf) : Json :=
  .mkObj [("requirement", h.requirement), ("goals", .arr (h.goals.map Json.str).toArray)]

def FunctionResult.toJson (f : FunctionResult) : Json :=
  .mkObj [("signature", f.signature), ("status", f.status),
    ("open", .arr (f.opens.map OpenHalf.toJson).toArray), ("error", optJson .str f.error)]

def Result.toJson (r : Result) : Json :=
  let hash (alg : String) : Option String → Json := optJson fun h => .mkObj [(alg, h)]
  .mkObj [
    ("schemaVersion", (0 : Nat)),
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
    ("theorem", optJson (fun t => .mkObj [("name", t.name), ("statement", t.statement),
      ("axioms", .arr (t.axioms.map Json.str).toArray)]) r.theoremResult),
    ("functions", .arr (r.functions.map FunctionResult.toJson).toArray),
    ("trusted", .arr (trusted.map Json.str).toArray)]

/-- A function's result from the JSON object `vc_meets` logs (`ratsol.vc.jsonReport`). -/
def FunctionResult.fromJson? (j : Json) : Except String FunctionResult := do
  let signature ← (← j.getObjVal? "signature").getStr?
  let status ← (← j.getObjVal? "status").getStr?
  let opens ← (← (← j.getObjVal? "open").getArr?).toList.mapM fun h => do
    let goals ← (← (← h.getObjVal? "goals").getArr?).toList.mapM (·.getStr?)
    return { requirement := ← (← h.getObjVal? "requirement").getStr?, goals : OpenHalf }
  let error ← match j.getObjVal? "error" with
    | .ok .null | .error _ => pure none
    | .ok e => some <$> e.getStr?
  return { signature, status, opens, error }

end Ratsol.Verify
