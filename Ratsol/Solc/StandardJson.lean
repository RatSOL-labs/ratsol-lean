import Lean.Data.Json
import Ratsol.Layout.Storage
import Ratsol.Abi.Selector
import Ratsol.Solc.Location

/-!
# Reading `solc`'s standard JSON output

`solc --standard-json` compiles a set of sources and returns, among other things, the AST of each
source and, for each contract, its `storageLayout` and `evm.methodIdentifiers`. This module reads a
contract from that output, in two parts that come from different places:

- `Declarations`, from the AST: the state variables (name and type, in declaration order) and the
  functions a call can reach by selector (`external` and `public` functions, and the getters of
  `public` state variables). This is the source as written, before `solc` decides anything about
  storage or selectors. A `constant` is not among the variables: `solc` writes its value where it is
  used, so it has no storage, and only the getter of a `public` one is declared. The types of the
  constructor's parameters come from the AST too (`readConstructorParams`).
- `Reported`, what `solc` computed from it: where each variable is stored (`storageLayout`) and the
  selector of each function (`methodIdentifiers`).

`Ratsol.Solc.CrossCheck` recomputes the second from the first in Lean and compares.

Reading is strict: a contract with anything outside the supported subset (a base contract, a
storage base slot set with `layout at`, an `immutable` or `transient` state variable, a type that is
not in `Ratsol.Abi.SolType`) is an error, not something to skip, so that no part of the contract's
storage or interface goes unchecked. Only a constructor parameter outside the subset does not stop the
reading: `Contract.constructorParams` then holds the reason, for whoever needs the constructor. Nor
do `receive` and `fallback`, which have no selector: `Contract.unselected` names the ones the contract
has. `Contract.calldataReads` names what its code reads calldata with besides its parameters. Whoever
proves something about the contract must look at both.

An error about a declaration ends with its place, ` (<file>:<line>)`, as far as the `Sources` given
to the reader tell it.
-/

namespace Ratsol.Solc

open Lean (Json)
open Ratsol.Abi Ratsol.Layout

/-- A function that a call reaches by selector: its name and its parameters' types. -/
structure Function where
  name : String
  params : List SolType
  deriving DecidableEq, Repr

/-- The function's canonical signature. -/
def Function.signature (f : Function) : String := Ratsol.Abi.signature f.name f.params

/-- What the AST declares. -/
structure Declarations where
  /-- State variables in storage, in declaration order: every one but the constants. -/
  vars : List Decl
  /-- `external` and `public` functions and getters, in declaration order. -/
  functions : List Function
  deriving Repr

/-- One variable of `storageLayout`. -/
structure StorageEntry where
  label : String
  /-- The type's `label` in `storageLayout.types`, such as `uint128` or `mapping(address => uint256)`. -/
  typeLabel : String
  slot : Nat
  offset : Nat
  /-- The type's `numberOfBytes`. -/
  size : Nat
  deriving DecidableEq, Repr

/-- What `solc` computed. -/
structure Reported where
  storage : List StorageEntry
  /-- Signature and selector of each function, from `methodIdentifiers`. -/
  methods : List (String × Nat)
  deriving Repr

/-- A contract read from the output. -/
structure Contract where
  source : String
  name : String
  decls : Declarations
  /-- The types of the constructor's parameters, or why they are outside the supported subset. The
  reason is kept instead of failing: the functions' theorems do not need the constructor. -/
  constructorParams : Except String (List SolType)
  /-- `receive` and `fallback`, those the contract has: a call runs them without their selector. -/
  unselected : List Found
  /-- What the source reads calldata with, besides parameters: `msg.data`, or a builtin of inline
  assembly (`readCalldataReads`). -/
  calldataReads : List Found
  reported : Reported
  deriving Repr

/-! ## JSON helpers -/

private def withContext {α : Type} (ctx : String) (x : Except String α) : Except String α :=
  x.mapError (s!"{ctx}: " ++ ·)

private def getStr (j : Json) (k : String) : Except String String := do (← j.getObjVal? k).getStr?

private def getArr (j : Json) (k : String) : Except String (List Json) := do
  return (← (← j.getObjVal? k).getArr?).toList

/-- The members of a JSON object, sorted by key. -/
private def getMembers (j : Json) (k : String) : Except String (List (String × Json)) := do
  return (← (← j.getObjVal? k).getObj?).toList

/-- A natural number written in decimal digits only, as `storageLayout` writes slots and sizes. -/
def decimal? (s : String) : Option Nat :=
  if !s.isEmpty && s.all Char.isDigit then s.toNat? else none

/-- A number written in hexadecimal without `0x`, as `methodIdentifiers` writes selectors. -/
def hex? (s : String) : Option Nat :=
  if s.isEmpty then none else
  s.toList.foldlM (init := 0) fun n c =>
    if c.isDigit then some (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10))
    else none

private def getDecimal (j : Json) (k : String) : Except String Nat := do
  let s ← getStr j k
  match decimal? s with
  | some n => pure n
  | none => throw s!"`{k}` is not a decimal number: {s}"

/-! ## Declarations, from the AST -/

/-- The type an AST type name node stands for. -/
partial def typeOfTypeName (j : Json) (sources : Sources := []) : Except String SolType := do
  let typeString ← getStr (← j.getObjVal? "typeDescriptions") "typeString"
  let outside := s!"type `{typeString}` is outside the supported subset{sources.at j}"
  let t ← match ← getStr j "nodeType" with
    | "ElementaryTypeName" =>
      match SolType.ofElementaryName? typeString with
      | some t => pure t
      | none => throw outside
    | "Mapping" =>
      pure (.mapping (← typeOfTypeName (← j.getObjVal? "keyType") sources)
        (← typeOfTypeName (← j.getObjVal? "valueType") sources))
    | _ => throw outside
  if t.WellFormed then pure t else throw outside

/-- The parameters' types of a function or constructor definition; they must be value types. -/
def readParams (n : Json) (sources : Sources := []) : Except String (List SolType) := do
  (← getArr (← n.getObjVal? "parameters") "parameters").mapM fun p => do
    let t ← typeOfTypeName (← p.getObjVal? "typeName") sources
    unless t.IsValue do
      throw s!"only value-type parameters are in the supported subset{sources.at p}"
    return t

/-- What one member of a contract adds to its declarations. -/
def readMember (decls : Declarations) (n : Json) (sources : Sources := []) : Except String Declarations := do
  match ← getStr n "nodeType" with
  | "VariableDeclaration" =>
    let name ← getStr n "name"
    withContext s!"state variable `{name}`" do
      let mutability ← getStr n "mutability"
      let isPublic := (← getStr n "visibility") == "public"
      if mutability == "constant" then
        -- Its type may be one outside the subset, such as `string`: it takes no storage, and its
        -- getter has no parameters, since Solidity has no constant mappings or arrays.
        return if isPublic then { decls with functions := decls.functions ++ [⟨name, []⟩] } else decls
      unless mutability == "mutable" do
        throw s!"{mutability} state variables are outside the supported subset{sources.at n}"
      -- `solc` calls a transient variable mutable; where it is stored tells it apart
      if (getStr n "storageLocation").toOption == some "transient" then
        throw s!"transient state variables are outside the supported subset{sources.at n}"
      let t ← typeOfTypeName (← n.getObjVal? "typeName") sources
      let getter := if isPublic then [⟨name, getterParams t⟩] else []
      return { vars := decls.vars ++ [⟨name, t⟩], functions := decls.functions ++ getter }
  | "FunctionDefinition" =>
    let kind ← getStr n "kind"
    let visibility ← getStr n "visibility"
    if kind == "function" && (visibility == "external" || visibility == "public") then
      let name ← getStr n "name"
      withContext s!"function `{name}`" do
        return { decls with functions := decls.functions ++ [⟨name, ← readParams n sources⟩] }
    else
      -- Constructors, `receive`, `fallback`, internal and private functions have no selector.
      return decls
  | _ =>
    -- Events, errors and modifiers declare neither storage nor selectors. A struct or enum
    -- definition does neither on its own; a variable or parameter of such a type is rejected above.
    return decls

/-- The definition of contract `name` in the AST of a source. -/
def contractDefinition (ast : Json) (name : String) : Except String Json := do
  let defs ← (← getArr ast "nodes").filterM fun n => do
    if (← getStr n "nodeType") != "ContractDefinition" then return false
    return (← getStr n "name") == name
  match defs with
  | [c] => return c
  | _ => throw s!"expected one contract `{name}` in the AST, found {defs.length}"

/-- The declarations of contract `name` in the AST of a source. -/
def readDeclarations (ast : Json) (name : String) (sources : Sources := []) :
    Except String Declarations := do
  let c ← contractDefinition ast name
  let kind ← getStr c "contractKind"
  unless kind == "contract" do throw s!"`{name}` is a {kind}, not a contract{sources.at c}"
  if let base :: _ := ← getArr c "baseContracts" then
    throw s!"`{name}` inherits from other contracts, which is outside the supported \
      subset{sources.at base}"
  -- `contract C layout at <slot>` moves every state variable; the AST then has `storageLayout`.
  if let .ok spec := c.getObjVal? "storageLayout" then
    unless spec.isNull do
      throw s!"`{name}` sets its storage base slot (`layout at`), which is outside the supported \
        subset{sources.at spec}"
  (← getArr c "nodes").foldlM (readMember · · sources) ⟨[], []⟩

/-- The types of the constructor's parameters, in order, for contract `name` in the AST of a source:
none if the contract declares no constructor. An error if one is outside the supported subset.

Base contracts are not looked at: `readDeclarations` rejects a contract that has any. -/
def readConstructorParams (ast : Json) (name : String) (sources : Sources := []) :
    Except String (List SolType) := do
  let ctors ← (← getArr (← contractDefinition ast name) "nodes").filterM fun n => do
    if (← getStr n "nodeType") != "FunctionDefinition" then return false
    return (← getStr n "kind") == "constructor"
  match ctors with
  | [] => return []
  | [c] => withContext "constructor" (readParams c sources)
  | _ => throw s!"expected at most one constructor of `{name}` in the AST, found {ctors.length}"

/-- Which of `receive` and `fallback` contract `name` has in the AST of a source, in the order written.
A call whose calldata has no selector of the interface runs them.

Base contracts are not looked at: `readDeclarations` rejects a contract that has any. -/
def readUnselected (ast : Json) (name : String) (sources : Sources := []) :
    Except String (List Found) := do
  (← getArr (← contractDefinition ast name) "nodes").filterMapM fun n => do
    if (← getStr n "nodeType") != "FunctionDefinition" then return none
    let kind ← getStr n "kind"
    return if kind == "receive" || kind == "fallback" then some ⟨kind, sources.at n⟩ else none

/-- What the AST node `j`, or a node in it, reads calldata with: `msg.data`, or `calldatasize`,
`calldataload` or `calldatacopy` in inline assembly. In the order found, repeats included. -/
partial def calldataReadsIn (j : Json) (sources : Sources := []) : List Found :=
  match j with
  | .arr a => a.toList.flatMap (calldataReadsIn · sources)
  | .obj members =>
    let own : Except String (List Found) := do
      match ← getStr j "nodeType" with
      | "MemberAccess" =>
        let t ← getStr (← (← j.getObjVal? "expression").getObjVal? "typeDescriptions") "typeIdentifier"
        let isData := t == "t_magic_message" && (← getStr j "memberName") == "data"
        return if isData then [⟨"msg.data", sources.at j⟩] else []
      | "YulFunctionCall" =>
        let f ← getStr (← j.getObjVal? "functionName") "name"
        return if ["calldatasize", "calldataload", "calldatacopy"].contains f then [⟨f, sources.at j⟩] else []
      | _ => return []
    own.toOption.getD [] ++ members.toList.flatMap fun (_, v) => calldataReadsIn v sources
  | _ => []

/-- What the code of contract `name` of `source` reads calldata with (`calldataReadsIn`), each once
for every place.
It looks at the contract and at the free functions and libraries of every source of the output, since
the contract may call them. Other contracts are left out: without inheritance, their code does not
become a part of this one. -/
def readCalldataReads (out : Json) (source name : String) (sources : Sources := []) :
    Except String (List Found) := do
  let found ← (← getMembers out "sources").flatMapM fun (s, j) => do
    (← getArr (← j.getObjVal? "ast") "nodes").flatMapM fun n => do
      if (← getStr n "nodeType") == "ContractDefinition" then
        let isLibrary := (← getStr n "contractKind") == "library"
        let isContract := s == source && (← getStr n "name") == name
        unless isLibrary || isContract do return []
      return calldataReadsIn n sources
  return found.foldl (init := []) fun acc f => if acc.contains f then acc else acc ++ [f]

/-! ## What `solc` reported -/

def readStorageEntry (types : Json) (e : Json) : Except String StorageEntry := do
  let label ← getStr e "label"
  withContext s!"storageLayout entry `{label}`" do
    let typeId ← getStr e "type"
    let t ← types.getObjVal? typeId
    return { label, typeLabel := ← getStr t "label", slot := ← getDecimal e "slot",
             offset := ← (← e.getObjVal? "offset").getNat?, size := ← getDecimal t "numberOfBytes" }

def readReported (c : Json) : Except String Reported := do
  let layout ← c.getObjVal? "storageLayout"
  -- `null` for a contract without state variables, whose `storage` is then empty.
  let types ← layout.getObjVal? "types"
  let storage ← (← getArr layout "storage").mapM (readStorageEntry types)
  let methods ← (← getMembers (← c.getObjVal? "evm") "methodIdentifiers").mapM fun (sig, v) => do
    let s ← v.getStr?
    match hex? s with
    | some n => pure (sig, n)
    | none => throw s!"selector of `{sig}` is not hexadecimal: {s}"
  return { storage, methods }

/-! ## Contracts -/

/-- `solc`'s errors in the output; warnings are not errors. -/
def compileErrors (out : Json) : List String :=
  match out.getObjVal? "errors" with
  | .ok (.arr es) => es.toList.filterMap fun e =>
    match getStr e "severity", getStr e "formattedMessage" with
    | .ok "error", .ok m => some m
    | .ok "error", _ => some "(error without message)"
    | _, _ => none
  | _ => []

/-- Every contract in the output, as source and name. -/
def contractNames (out : Json) : Except String (List (String × String)) := do
  let sources ← getMembers out "contracts"
  sources.flatMapM fun (source, cs) => do
    return (← cs.getObj?).toList.map fun (name, _) => (source, name)

/-- Contract `name` of `source`, read from `out`. -/
def readContract (out : Json) (source name : String) (sources : Sources := []) :
    Except String Contract :=
  withContext s!"{source}:{name}" do
    let errors := compileErrors out
    unless errors.isEmpty do throw s!"solc reported errors:\n{"\n".intercalate errors}"
    let ast ← (← (← out.getObjVal? "sources").getObjVal? source).getObjVal? "ast"
    let c ← (← (← out.getObjVal? "contracts").getObjVal? source).getObjVal? name
    return { source, name, decls := ← readDeclarations ast name sources,
             constructorParams := readConstructorParams ast name sources,
             unselected := ← readUnselected ast name sources,
             calldataReads := ← readCalldataReads out source name sources, reported := ← readReported c }

/-- Every contract of the output. -/
def readContracts (text : String) : Except String (List Contract) := do
  let out ← Json.parse text
  (← contractNames out).mapM fun (source, name) => readContract out source name

end Ratsol.Solc
