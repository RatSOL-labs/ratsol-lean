import Lean.Data.Json
import Ratsol.Layout.Storage
import Ratsol.Abi.Event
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
  used, so it has no storage, and only the getter of a `public` one is declared. An `immutable` has no
  storage either; its declaration is kept apart, with the number the Yul names it by. The types of the
  constructor's parameters come from the AST too (`readConstructorParams`). What a contract inherits
  is read from the definitions of its base contracts, in the order of its linearization (`lineage`).
- `Reported`, what `solc` computed from it: where each variable is stored (`storageLayout`) and the
  selector of each function (`methodIdentifiers`).

`Ratsol.Solc.CrossCheck` recomputes the second from the first in Lean and compares.

Reading is strict: a contract with anything outside the supported subset (a storage base slot set
with `layout at`, a `transient` state variable, a type that is not in `Ratsol.Abi.SolType`) is an error,
not something to skip, so that no part of the contract's
storage or interface goes unchecked. Only a constructor parameter outside the subset does not stop the
reading: `Contract.constructorParams` then holds the reason, for whoever needs the constructor. Nor
do `receive` and `fallback`, which have no selector: `Contract.unselected` names the ones the contract
has. An event with a parameter outside the subset does not stop the reading either (`readEvents`).
`Contract.calldataReads` names what its code reads calldata with besides its parameters. Whoever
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
  /-- State variables in storage: every one but the constants and the immutables, those of the
  most basic contract first, each contract's in declaration order. Two may have the same name, if they are private. -/
  vars : List Decl
  /-- `external` and `public` functions and getters: the contract's own first, each contract's in
  declaration order, without the ones it overrides. -/
  functions : List Function
  /-- The immutables, in the order of the variables. Two may have the same name, if they are private. -/
  immutables : List Immutable := []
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
  /-- The events it can emit, with the topics `solc` gives them. -/
  events : List Event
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

/-- What one member of a contract adds to its declarations. A function that `decls` already has
overrides the one of `n`: a call never reaches `n` by selector. -/
def readMember (decls : Declarations) (n : Json) (sources : Sources := []) : Except String Declarations := do
  let withFunction (f : Function) : List Function :=
    if decls.functions.contains f then decls.functions else decls.functions ++ [f]
  match ← getStr n "nodeType" with
  | "VariableDeclaration" =>
    let name ← getStr n "name"
    withContext s!"state variable `{name}`" do
      let mutability ← getStr n "mutability"
      let isPublic := (← getStr n "visibility") == "public"
      if mutability == "constant" then
        -- Its type may be one outside the subset, such as `string`: it takes no storage, and its
        -- getter has no parameters, since Solidity has no constant mappings or arrays.
        return if isPublic then { decls with functions := withFunction ⟨name, []⟩ } else decls
      if mutability == "immutable" then
        -- Solidity has immutables of value types only
        let t ← typeOfTypeName (← n.getObjVal? "typeName") sources
        let id ← (← n.getObjVal? "id").getNat?
        return { decls with
          immutables := decls.immutables ++ [⟨name, t, id⟩]
          functions := if isPublic then withFunction ⟨name, []⟩ else decls.functions }
      unless mutability == "mutable" do
        throw s!"{mutability} state variables are outside the supported subset{sources.at n}"
      -- `solc` calls a transient variable mutable; where it is stored tells it apart
      if (getStr n "storageLocation").toOption == some "transient" then
        throw s!"transient state variables are outside the supported subset{sources.at n}"
      let t ← typeOfTypeName (← n.getObjVal? "typeName") sources
      let functions := if isPublic then withFunction ⟨name, getterParams t⟩ else decls.functions
      return { decls with vars := decls.vars ++ [⟨name, t⟩], functions }
  | "FunctionDefinition" =>
    let kind ← getStr n "kind"
    let visibility ← getStr n "visibility"
    if kind == "function" && (visibility == "external" || visibility == "public") then
      let name ← getStr n "name"
      withContext s!"function `{name}`" do
        return { decls with functions := withFunction ⟨name, ← readParams n sources⟩ }
    else
      -- Constructors, `receive`, `fallback`, internal and private functions have no selector.
      return decls
  | _ =>
    -- Events (`readEvents`), errors and modifiers declare neither storage nor selectors. A struct or enum
    -- definition does neither on its own; a variable or parameter of such a type is rejected above.
    return decls

/-- Every contract, interface and library defined in the sources of the output, with its source. -/
def contractDefinitions (out : Json) : Except String (List (String × Json)) := do
  (← getMembers out "sources").flatMapM fun (source, j) => do
    let defs ← (← getArr (← j.getObjVal? "ast") "nodes").filterM fun n => do
      return (← getStr n "nodeType") == "ContractDefinition"
    return defs.map (source, ·)

/-- The definition of contract `name` of `source`, followed by those of the contracts and interfaces
it inherits from, in the order in which Solidity looks for a function: the most derived first. -/
def lineage (out : Json) (source name : String) : Except String (List Json) := do
  let all ← contractDefinitions out
  let own ← all.filterM fun (s, c) => return s == source && (← getStr c "name") == name
  let [(_, c)] := own | throw s!"expected one contract `{name}` in the AST, found {own.length}"
  let ids ← (← getArr c "linearizedBaseContracts").mapM (·.getNat?)
  let chain ← ids.mapM fun id => do
    let [(_, b)] := all.filter fun (_, c) => (c.getObjValAs? Nat "id").toOption == some id
      | throw s!"the AST does not have the base contract of `{name}` with the id {id}"
    return b
  -- the contract itself is the first of its linearization
  unless (chain.head?.bind fun b => (b.getObjValAs? Nat "id").toOption) == (c.getObjValAs? Nat "id").toOption do
    throw s!"the linearization of `{name}` does not start with it"
  return chain

/-- The declarations of a contract with the given `lineage`. -/
def readDeclarations (chain : List Json) (sources : Sources := []) : Except String Declarations := do
  let c :: _ := chain | throw "no contract"
  let name ← getStr c "name"
  let kind ← getStr c "contractKind"
  unless kind == "contract" do
    let article := if kind == "interface" then "an" else "a"
    throw s!"`{name}` is {article} {kind}, not a contract{sources.at c}"
  if (c.getObjValAs? Bool "abstract").toOption == some true then
    throw s!"`{name}` is an abstract contract, which cannot be deployed{sources.at c}"
  -- `contract C layout at <slot>` moves every state variable; the AST then has `storageLayout`. Only
  -- the most derived contract can have it.
  if let .ok spec := c.getObjVal? "storageLayout" then
    unless spec.isNull do
      throw s!"`{name}` sets its storage base slot (`layout at`), which is outside the supported \
        subset{sources.at spec}"
  -- a function is found from the most derived contract on; storage starts with the most basic one
  let parts ← chain.foldlM (init := []) fun parts b => do
    let functions := (parts.head?.map (·.functions)).getD []
    return (← (← getArr b "nodes").foldlM (readMember · · sources) { vars := [], functions }) :: parts
  return { vars := parts.flatMap (·.vars), functions := (parts.head?.map (·.functions)).getD [],
           immutables := parts.flatMap (·.immutables) }

/-- The types of the constructor's parameters, in order, for a contract with the given `lineage`: none
if the contract declares no constructor. An error if one is outside the supported subset. The
constructors of base contracts do not count: the contract itself gives them their arguments. -/
def readConstructorParams (chain : List Json) (sources : Sources := []) :
    Except String (List SolType) := do
  let c :: _ := chain | throw "no contract"
  let ctors ← (← getArr c "nodes").filterM fun n => do
    if (← getStr n "nodeType") != "FunctionDefinition" then return false
    return (← getStr n "kind") == "constructor"
  match ctors with
  | [] => return []
  | [c] => withContext "constructor" (readParams c sources)
  | _ => throw s!"expected at most one constructor of `{← getStr c "name"}` in the AST, found \
      {ctors.length}"

/-- Which of `receive` and `fallback` a contract with the given `lineage` has, its own or inherited,
each once: the one of the most derived contract, which overrides the others. A call whose calldata has
no selector of the interface runs them. A `fallback` that takes the calldata as a parameter and returns
data is `fallback(bytes)`. -/
def readUnselected (chain : List Json) (sources : Sources := []) : Except String (List Found) := do
  let found ← chain.flatMapM fun c => do
    (← getArr c "nodes").filterMapM fun n => do
      if (← getStr n "nodeType") != "FunctionDefinition" then return none
      let kind ← getStr n "kind"
      unless kind == "receive" || kind == "fallback" do return none
      let takesData := !(← getArr (← n.getObjVal? "parameters") "parameters").isEmpty
      return some (kind, (⟨if takesData then kind ++ "(bytes)" else kind, sources.at n⟩ : Found))
  return (found.foldl (init := []) fun acc f =>
    if acc.any (·.1 == f.1) then acc else acc ++ [f]).map (·.2)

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

/-- What the code of a contract with the given `lineage` reads calldata with (`calldataReadsIn`), each
once for every place. It looks at the contract, at those it inherits from, and at the free functions
and libraries of every source of the output, since the contract may call them. The code of other
contracts does not become a part of this one. -/
def readCalldataReads (out : Json) (chain : List Json) (sources : Sources := []) :
    Except String (List Found) := do
  let shared ← (← getMembers out "sources").flatMapM fun (_, j) => do
    (← getArr (← j.getObjVal? "ast") "nodes").filterM fun n => do
      if (← getStr n "nodeType") != "ContractDefinition" then return true
      return (← getStr n "contractKind") == "library"
  let found := (chain ++ shared).flatMap (calldataReadsIn · sources)
  return found.foldl (init := []) fun acc f => if acc.contains f then acc else acc ++ [f]

/-- The event an `EventDefinition` node defines. -/
def readEvent (n : Json) : Except String Event := do
  let name ← getStr n "name"
  withContext s!"event `{name}`" do
    let params ← (← getArr (← n.getObjVal? "parameters") "parameters").mapM fun p => do
      let type := (typeOfTypeName (← p.getObjVal? "typeName")).toOption.filter fun t => decide t.IsValue
      return ({ type, indexed := ← (← p.getObjVal? "indexed").getBool? } : EventParam)
    let topic ← getStr n "eventSelector"
    let some topic := hex? topic | throw s!"its topic is not hexadecimal: {topic}"
    return { name, params, anonymous := ← (← n.getObjVal? "anonymous").getBool?, topic }

/-- The events that a contract with the given `lineage` can emit, each once: those it defines or
inherits, and those of libraries, other contracts or the file level that its code emits (`usedEvents`).
Two with the same name, parameters and topic are one event, such as the one of an interface that the
contract defines again. -/
def readEvents (out : Json) (chain : List Json) : Except String (List Event) := do
  let c :: _ := chain | throw "no contract"
  let ids ← (← getArr c "usedEvents").mapM (·.getNat?)
  let nodes ← (← getMembers out "sources").flatMapM fun (_, j) => do
    (← getArr (← j.getObjVal? "ast") "nodes").flatMapM fun n => do
      if (← getStr n "nodeType") == "ContractDefinition" then getArr n "nodes" else return [n]
  let events ← ids.mapM fun id => do
    let some n := nodes.find? fun n => (n.getObjValAs? Nat "id").toOption == some id
      | throw s!"the AST does not have the event with the id {id}"
    readEvent n
  return events.foldl (init := []) fun acc e => if acc.contains e then acc else acc ++ [e]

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
    let chain ← lineage out source name
    let c ← (← (← out.getObjVal? "contracts").getObjVal? source).getObjVal? name
    return { source, name, decls := ← readDeclarations chain sources,
             constructorParams := readConstructorParams chain sources,
             unselected := ← readUnselected chain sources,
             calldataReads := ← readCalldataReads out chain sources,
             events := ← readEvents out chain, reported := ← readReported c }

/-- Every contract of the output that can be deployed: interfaces, libraries and abstract contracts are
left out. -/
def readContracts (text : String) : Except String (List Contract) := do
  let out ← Json.parse text
  let deployable ← (← contractNames out).filterM fun (source, name) => do
    let c :: _ ← lineage out source name | return false
    return (← getStr c "contractKind") == "contract" &&
      (c.getObjValAs? Bool "abstract").toOption != some true
  deployable.mapM fun (source, name) => readContract out source name

end Ratsol.Solc
