import Ratsol.Solc.CrossCheck
import Ratsol.Spec.Statement
import Ratsol.Yul.Lower
import Ratsol.Verify.Result
import Ratsol.Verify.Environment

/-!
# From `solc`'s output and a specification to what Lean is asked to prove

`prepare` reads `solc`'s standard JSON output for one contract, and the text of a specification,
and either stops with a result (`ERROR` or `UNSUPPORTED`, and whatever it learned before stopping)
or returns what the theorem is stated about: the contract's Yul text, its interface and the
specification text. In order:

1. The output must be JSON without errors from `solc`, and name the contract exactly once.
2. The contract must be compiled by the pinned compiler with the pinned settings (`pinned`): the
   proofs are about the Yul this compiler produces, on the EVM version the semantics models.
3. Its Yul, bytecode and metadata are read and hashed for the report.
4. Its declarations must be in the supported subset (`UNSUPPORTED` otherwise), and Lean's storage
   layout and selectors must agree with `solc`'s (`ERROR` otherwise). It must have neither `receive`
   nor `fallback` (`checkUnselected`), and its source must not read calldata besides its parameters
   (`checkCalldata`) (`UNSUPPORTED` otherwise).
5. Its Yul must be in the subset the parser reads, and its runtime and creation code must not use
   what the model has only a default for, such as the block's timestamp, or other contracts
   (`checkEnvironment`) (`UNSUPPORTED` otherwise).
6. The specification must check against the contract's interface (`ERROR` otherwise).

The interface passed on is the declarations from the AST with the selectors Lean computes, which
step 4 checked against `solc`'s.
-/

namespace Ratsol.Verify

open Lean (Json)
open Ratsol.Solc Ratsol.Spec

/-- The compiler `ratsol verify` supports: version, `viaIR` and EVM version. -/
structure Pin where
  version : String
  viaIR : Bool
  evmVersion : String

/-- `solc` 0.8.39, via-IR, for Cancun (the only EVM version the semantics models). -/
def pinned : Pin := ⟨"0.8.39+commit.ce47f2c8", true, "cancun"⟩

/-- What Lean is asked to prove, and what the report says about it. -/
structure Prepared where
  source : String
  name : String
  compiler : Compiler
  hashes : Hashes
  /-- `solc`'s `irOptimized` for the contract. -/
  yul : String
  spec : String
  iface : Interface
  /-- The signatures of the specified functions, in the order written. -/
  functions : List String
  /-- Whether the specification has an invariant: the theorem about the functions then says that
      they keep it, and a second one is needed, that the deployment establishes it. -/
  invariant : Bool := false
  /-- The types of the constructor's parameters, or why they are outside the supported subset. Only
      the theorem about the deployment needs them. -/
  constructorParams : Except String (List Ratsol.Abi.SolType) := .ok []

/-- How a result starts when the specification has been read. -/
def initial (spec : String) : Result :=
  { status := .error, reason := none, hashes := { specification := specHash spec } }

/-- Stops with `status` and `reason`, keeping what `r` already knows. -/
def stop {α : Type} (r : Result) (status : Status) (reason : String) : Except Result α :=
  .error { r with status, reason := some reason }

/-- Turns an error message into a stop. -/
def orStop {α : Type} (r : Result) (status : Status) (context : String) :
    Except String α → Except Result α
  | .ok a => .ok a
  | .error e => stop r status s!"{context}: {e}"

/-- Contract `name` in the output: its source unit, if exactly one contract has that name. -/
def findContract (r : Result) (out : Json) (name : String) : Except Result String := do
  let all ← orStop r .error "solc's output" (contractNames out)
  match all.filter (·.2 == name) with
  | [(source, _)] => pure source
  | [] =>
    let names := ", ".intercalate (all.map fun (s, n) => s!"{s}:{n}")
    stop r .error s!"solc's output has no contract named {name} (it has: {names})"
  | several =>
    let sources := ", ".intercalate (several.map (·.1))
    stop r .error s!"several contracts are named {name}, in {sources}"

/-- Checks the compiler against `pinned`. -/
def checkPinned (r : Result) (c : Compiler) : Except Result Unit := do
  unless c.version == pinned.version do
    stop r .error s!"the contract was compiled by solc {c.version}; ratsol verify supports only \
      solc {pinned.version}"
  unless c.viaIR == pinned.viaIR do
    stop r .error "the contract was not compiled via IR (viaIR); ratsol verify proves properties \
      of the Yul solc produces, which the legacy pipeline does not use"
  unless c.evmVersion == pinned.evmVersion do
    stop r .error s!"the contract was compiled for the EVM version {c.evmVersion}; ratsol verify \
      supports only {pinned.evmVersion}, the version its semantics models"

/-- Contract `name` in `solc`'s output, compiled by the pinned compiler. -/
structure Compiled where
  /-- `solc`'s whole output. -/
  out : Json
  source : String
  name : String
  /-- The contract's entry in the output. -/
  entry : Json
  compiler : Compiler

/-- Steps 1 and 2: finds contract `name` in `solc`'s output `outText` and checks its compiler.
    Returns it with `r` and what it learned. -/
def readCompiled (r : Result) (outText name : String) : Except Result (Result × Compiled) := do
  let out ← orStop r .error "solc's output is not JSON" (Json.parse outText)
  let errors := compileErrors out
  unless errors.isEmpty do stop r .error s!"solc reported errors:\n{"\n".intercalate errors}"
  let source ← findContract r out name
  let r := { r with contract := some (source, name) }
  let entry ← orStop r .error "solc's output" (contractEntry out source name)
  let compiler ← orStop r .error "solc's output" (readCompiler entry)
  let r := { r with compiler := some compiler }
  checkPinned r compiler
  if refersToLibrary entry then
    stop r .unsupported "the contract uses a library, which is outside the supported subset"
  return (r, { out, source, name, entry, compiler })

/-- Step 4: the contract, and its interface from its declarations. -/
def readInterface (r : Result) (c : Compiled) : Except Result (Contract × Interface) := do
  let contract ← orStop r .unsupported "the contract is outside the supported subset"
    (readContract c.out c.source c.name)
  let diffs := (check contract).filter (!·.ok)
  unless diffs.isEmpty do
    stop r .error s!"solc's storage layout or selectors differ from Lean's:\n\
      {"\n".intercalate (diffs.map Finding.render)}"
  return (contract, ⟨c.name, contract.decls.vars,
    contract.decls.functions.map fun f => (f.signature, Ratsol.Abi.selector f.signature)⟩)

/-- Refuses a contract with `receive` or `fallback`. A specification cannot describe them yet, and the
    theorem is about calls to the functions it describes, so a `PROVED` result would hide that a call
    that runs one of them may do anything, such as break the invariant. -/
def checkUnselected (c : Contract) : Except String Unit :=
  unless c.unselected.isEmpty do
    throw s!"it has {" and ".intercalate (c.unselected.map fun f => s!"a `{f.name}` function{f.place}")}, which a \
      specification cannot describe yet"

/-- Refuses a contract whose source reads calldata besides its parameters, with `msg.data` or in inline
    assembly. The theorem is about calldata that is exactly a selector and its encoded arguments, but
    a caller may add bytes after them. The code `solc` writes for the parameters does not look at
    those, and reverts if the arguments are too short or not values of their types; code that reads
    calldata itself may do anything with them. -/
def checkCalldata (c : Contract) : Except String Unit :=
  unless c.calldataReads.isEmpty do
    throw s!"its source, or a library or free function compiled with it, reads calldata directly \
      ({", ".intercalate (c.calldataReads.map (·.render))}), and a specification says nothing about calldata with \
      more than a function's arguments"

/-- Reads `solc`'s output `outText` for contract `name` and the specification `spec`. -/
def prepare (outText : String) (name : String) (spec : String) : Except Result Prepared := do
  let (r, c) ← readCompiled (initial spec) outText name
  let artifacts ← orStop r .error "solc's output" (readArtifacts c.entry)
  let r := { r with hashes := { r.hashes with
    yul := Ratsol.Spec.Sha256.hashHex artifacts.irOptimized.toUTF8
    creationBytecode := keccak256Hex artifacts.creation
    runtimeBytecode := keccak256Hex artifacts.runtime } }
  let (contract, iface) ← readInterface r c
  orStop r .unsupported "the contract is outside the supported subset" (checkUnselected contract)
  orStop r .unsupported "the contract is outside the supported subset" (checkCalldata contract)
  let _ ← orStop r .unsupported "the Yul is outside the subset the parser reads"
    (Ratsol.Yul.readRuntime artifacts.irOptimized)
  orStop r .unsupported "the contract depends on what ratsol verify does not model"
    (checkEnvironment artifacts.irOptimized)
  let checked ← orStop r .error "the specification does not check" (checkText iface spec)
  return { source := c.source, name, compiler := c.compiler, hashes := r.hashes,
           yul := artifacts.irOptimized, spec, iface,
           functions := checked.functions.map FunSpec.signature,
           invariant := checked.hasInvariant,
           constructorParams := contract.constructorParams }

end Ratsol.Verify
