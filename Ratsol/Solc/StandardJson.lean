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
  The structs that the variables and the parameters have the types of come with their members.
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
`Contract.calldataReads` names what its code reads calldata with besides its parameters,
`Contract.calldataWrites` the calldata variables that its inline assembly sets, and
`Contract.calldataPointers` the function pointers through which inline assembly could make one. Whoever proves
something about the contract must look at all four.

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
  /-- The ABI names of the structs among the parameters' types (`Ratsol.Layout.structTuples`). -/
  tuples : List (String × String) := []
  deriving DecidableEq, Repr

/-- The function's canonical signature. -/
def Function.signature (f : Function) : String := Ratsol.Abi.signature f.name f.params f.tuples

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
  /-- The structs that `vars` and the parameters and return values of `functions` have the types of, and
  those these need, each after the ones its members have the types of. A return value may have a type
  outside the supported subset: then its structs are left out. -/
  structs : List StructDecl := []
  deriving Repr

/-- One variable of `storageLayout`, or a member of one that is a struct, by the path to it. -/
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
  /-- The variables, each struct replaced by its members. -/
  storage : List StorageEntry
  /-- Signature and selector of each function, from `methodIdentifiers`. -/
  methods : List (String × Nat)
  /-- Each struct in `storageLayout.types`, by its `label`: the number of its bytes, and its members, with
  slots counted from the one where the struct starts. -/
  structs : List (String × Nat × List StorageEntry) := []
  deriving Repr

/-- A contract read from the output. -/
structure Contract where
  source : String
  name : String
  decls : Declarations
  /-- The types of the constructor's parameters, a struct as the types of its members, or why they are
  outside the supported subset. The reason is kept instead of failing: the functions' theorems do not need
  the constructor. -/
  constructorParams : Except String (List SolType)
  /-- `receive` and `fallback`, those the contract has: a call runs them without their selector. -/
  unselected : List Found
  /-- What the source reads calldata with, besides parameters: `msg.data`, or a builtin of inline
  assembly (`readCalldataReads`). -/
  calldataReads : List Found
  /-- The calldata variables that inline assembly sets, such as `a.offset` (`readCalldataWrites`):
  Solidity code then reads calldata wherever they point. -/
  calldataWrites : List Found
  /-- The function pointers with a calldata parameter or return value (`readCalldataPointers`). -/
  calldataPointers : List Found
  /-- The blocks of inline assembly in the code that the contract may run (`readAssembly`). -/
  assembly : List Found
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

/-- The structs that a type may name, by the `id` of their definition in the AST: for one in the supported
subset, those its members need, and then the struct itself; for another, why it is outside; nothing for
an id that is not a struct's. -/
abbrev Structs := Nat → Option (Except String (List StructDecl))

/-- `a` and those of `b` that it does not have. Two structs of different sources can have the same name,
which is then not enough to tell them apart. -/
def mergeStructs (a b : List StructDecl) : Except String (List StructDecl) :=
  b.foldlM (init := a) fun acc s =>
    match acc.find? (·.name == s.name) with
    | none => return acc ++ [s]
    | some s' =>
      if s' == s then return acc
      else throw s!"two different structs are named `{s.name}`, which is outside the supported subset"

/-- The `id` of the definition that a user-defined type name refers to. -/
private def definitionId? (j : Json) : Option Nat :=
  (j.getObjVal? "referencedDeclaration" >>= Json.getNat?).toOption

/-- The type an AST type name node stands for. -/
partial def typeOfTypeName (j : Json) (sources : Sources := []) (structs : Structs := fun _ => none) :
    Except String SolType := do
  let typeString ← getStr (← j.getObjVal? "typeDescriptions") "typeString"
  let outside := s!"type `{typeString}` is outside the supported subset{sources.at j}"
  let t ← match ← getStr j "nodeType" with
    | "ElementaryTypeName" =>
      match SolType.ofElementaryName? typeString with
      | some t => pure t
      | none => throw outside
    | "Mapping" =>
      pure (.mapping (← typeOfTypeName (← j.getObjVal? "keyType") sources structs)
        (← typeOfTypeName (← j.getObjVal? "valueType") sources structs))
    | "UserDefinedTypeName" =>
      match definitionId? j >>= structs with
      | none => throw outside
      | some r =>
        match (← r).getLast? with
        | some s => pure (.struct s.name)
        | none => throw outside
    | _ => throw outside
  if t.WellFormed then pure t else throw outside

/-- The structs that the type of an AST type name node needs, itself included, each after those its
members need. -/
partial def structsOfTypeName (j : Json) (structs : Structs) : Except String (List StructDecl) := do
  match ← getStr j "nodeType" with
  | "Mapping" => structsOfTypeName (← j.getObjVal? "valueType") structs
  | "UserDefinedTypeName" =>
    match definitionId? j >>= structs with
    | none => return []
    | some r => r
  | _ => return []

/-- The struct definitions of the output, by `id`: those of the source files and those of contracts,
interfaces and libraries. -/
def structDefinitions (out : Json) : Except String (List (Nat × Json)) := do
  let nodes ← (← getMembers out "sources").flatMapM fun (_, j) => do
    (← getArr (← j.getObjVal? "ast") "nodes").flatMapM fun n => do
      if (← getStr n "nodeType") == "ContractDefinition" then getArr n "nodes" else return [n]
  nodes.filterMapM fun n => do
    unless (← getStr n "nodeType") == "StructDefinition" do return none
    return some (← (← n.getObjVal? "id").getNat?, n)

/-- The struct with the definition `id`, inside the definitions `path`, as `Structs` gives it. A struct
that contains a mapping to itself is outside the subset. -/
partial def structOf (defs : List (Nat × Json)) (sources : Sources) (path : List Nat) : Structs := fun id => do
  let d ← defs.lookup id
  some do
    let name ← getStr d "canonicalName"
    withContext s!"struct `{name}`" do
      if path.contains id then
        throw s!"a struct that contains itself is outside the supported subset{sources.at d}"
      let inner := structOf defs sources (id :: path)
      let members ← getArr d "members"
      let decls ← members.mapM fun m => do
        return (⟨← getStr m "name", ← typeOfTypeName (← m.getObjVal? "typeName") sources inner⟩ : Decl)
      let needed ← members.foldlM (init := []) fun acc m => do
        mergeStructs acc (← structsOfTypeName (← m.getObjVal? "typeName") inner)
      return needed ++ [⟨name, decls⟩]

/-- The structs defined in the output. -/
def readStructs (out : Json) (sources : Sources := []) : Except String Structs := do
  return structOf (← structDefinitions out) sources []

/-- The parameters' types of a function or constructor definition, and the structs they need. A parameter
must have a value type, or be a struct whose members do. -/
def readParams (n : Json) (sources : Sources := []) (structs : Structs := fun _ => none) :
    Except String (List SolType × List StructDecl) := do
  (← getArr (← n.getObjVal? "parameters") "parameters").foldlM (init := ([], [])) fun (ts, ss) p => do
    let name ← p.getObjVal? "typeName"
    let t ← typeOfTypeName name sources structs
    let needed ← structsOfTypeName name structs
    unless (expandTypes needed [t]).all (decide ·.IsValue) do
      throw s!"only value-type parameters are in the supported subset{sources.at p}"
    return (ts ++ [t], ← mergeStructs ss needed)

/-- The structs that the return values of a function definition need, without those outside the supported
subset. -/
def returnedStructs (n : Json) (structs : Structs) : Except String (List StructDecl) := do
  (← getArr (← n.getObjVal? "returnParameters") "parameters").foldlM (init := []) fun acc p => do
    let some name := (p.getObjVal? "typeName").toOption | return acc
    match structsOfTypeName name structs with
    | .ok needed => mergeStructs acc needed
    | .error _ => return acc

/-- What one member of a contract adds to its declarations. A function that `decls` already has
overrides the one of `n`: a call never reaches `n` by selector. -/
def readMember (decls : Declarations) (n : Json) (sources : Sources := [])
    (structs : Structs := fun _ => none) : Except String Declarations := do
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
        return if isPublic then { decls with functions := withFunction { name, params := [] } } else decls
      if mutability == "immutable" then
        -- Solidity has immutables of value types only
        let t ← typeOfTypeName (← n.getObjVal? "typeName") sources
        let id ← (← n.getObjVal? "id").getNat?
        return { decls with
          immutables := decls.immutables ++ [⟨name, t, id⟩]
          functions := if isPublic then withFunction { name, params := [] } else decls.functions }
      unless mutability == "mutable" do
        throw s!"{mutability} state variables are outside the supported subset{sources.at n}"
      -- `solc` calls a transient variable mutable; where it is stored tells it apart
      if (getStr n "storageLocation").toOption == some "transient" then
        throw s!"transient state variables are outside the supported subset{sources.at n}"
      let t ← typeOfTypeName (← n.getObjVal? "typeName") sources structs
      let needed ← structsOfTypeName (← n.getObjVal? "typeName") structs
      let functions := if isPublic then withFunction { name, params := getterParams t } else decls.functions
      return { decls with vars := decls.vars ++ [⟨name, t⟩], functions,
                           structs := ← mergeStructs decls.structs needed }
  | "FunctionDefinition" =>
    let kind ← getStr n "kind"
    let visibility ← getStr n "visibility"
    if kind == "function" && (visibility == "external" || visibility == "public") then
      let name ← getStr n "name"
      withContext s!"function `{name}`" do
        let (params, needed) ← readParams n sources structs
        let all ← mergeStructs needed (← returnedStructs n structs)
        return { decls with functions := withFunction ⟨name, params, structTuples needed⟩,
                             structs := ← mergeStructs decls.structs all }
    else
      -- Constructors, `receive`, `fallback`, internal and private functions have no selector.
      return decls
  | _ =>
    -- Events (`readEvents`), errors and modifiers declare neither storage nor selectors. A struct or enum
    -- definition does neither on its own; a variable or parameter of such a type is read above.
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
def readDeclarations (chain : List Json) (sources : Sources := [])
    (structs : Structs := fun _ => none) : Except String Declarations := do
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
    return (← (← getArr b "nodes").foldlM (readMember · · sources structs) { vars := [], functions }) :: parts
  return { vars := parts.flatMap (·.vars), functions := (parts.head?.map (·.functions)).getD [],
           immutables := parts.flatMap (·.immutables),
           structs := ← parts.foldlM (init := []) fun acc p => mergeStructs acc p.structs }

/-- The types of the constructor's parameters, in order, a struct as the types of its members, for a
contract with the given `lineage`: none if the contract declares no constructor. An error if one is
outside the supported subset. The constructors of base contracts do not count: the contract itself gives them their arguments. -/
def readConstructorParams (chain : List Json) (sources : Sources := [])
    (structs : Structs := fun _ => none) : Except String (List SolType) := do
  let c :: _ := chain | throw "no contract"
  let ctors ← (← getArr c "nodes").filterM fun n => do
    if (← getStr n "nodeType") != "FunctionDefinition" then return false
    return (← getStr n "kind") == "constructor"
  match ctors with
  | [] => return []
  | [c] => withContext "constructor" do
    let (params, needed) ← readParams c sources structs
    return expandTypes needed params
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

/-- The nodes of the code that a contract with the given `lineage` may run: the contract, those it
inherits from, and the free functions and libraries of every source of the output, since the contract
may call them. The code of other contracts does not become a part of this one. -/
def codeNodes (out : Json) (chain : List Json) : Except String (List Json) := do
  let shared ← (← getMembers out "sources").flatMapM fun (_, j) => do
    (← getArr (← j.getObjVal? "ast") "nodes").filterM fun n => do
      if (← getStr n "nodeType") != "ContractDefinition" then return true
      return (← getStr n "contractKind") == "library"
  return chain ++ shared

/-- What `find` finds in that code (`codeNodes`), each once for every place. -/
def findInCode (out : Json) (chain : List Json) (find : Json → List Found) :
    Except String (List Found) := do
  let found := (← codeNodes out chain).flatMap find
  return found.foldl (init := []) fun acc f => if acc.contains f then acc else acc ++ [f]

/-- What the code of a contract with the given `lineage` reads calldata with (`calldataReadsIn`). -/
def readCalldataReads (out : Json) (chain : List Json) (sources : Sources := []) :
    Except String (List Found) :=
  findInCode out chain (calldataReadsIn · sources)

/-- The nodes in `j` with the given `nodeType`, `j` included, in the order found. -/
partial def nodesOfType (type : String) (j : Json) : List Json :=
  match j with
  | .arr a => a.toList.flatMap (nodesOfType type)
  | .obj members =>
    (if (getStr j "nodeType").toOption == some type then [j] else []) ++
      members.toList.flatMap fun (_, v) => nodesOfType type v
  | _ => []

/-- The variables that inline assembly in `j` assigns to, if `which` has the `id` of their declaration:
each as written there, such as `x`, `x.offset` or `x.length`. A block lists the places where it names a
variable of Solidity (`externalReferences`); any other name is a variable of its own. -/
def assemblyWritesIn (which : Nat → Bool) (j : Json) (sources : Sources := []) : List Found :=
  (nodesOfType "InlineAssembly" j).flatMap fun block =>
    let references := ((getArr block "externalReferences").toOption.getD []).filter fun r =>
      (r.getObjValAs? Nat "declaration").toOption.any which
    let places := references.filterMap fun r => (getStr r "src").toOption
    (nodesOfType "YulAssignment" block).flatMap fun a =>
      ((getArr a "variableNames").toOption.getD []).filterMap fun x => do
        guard (places.contains (← (getStr x "src").toOption))
        return ⟨← (getStr x "name").toOption, sources.at x⟩

/-- The calldata variables that inline assembly sets in the code of a contract with the given
`lineage`: parameters, return values and local variables. For an array or `bytes` it sets `x.offset` or
`x.length`, for a struct or an array of fixed size `x` itself. -/
def readCalldataWrites (out : Json) (chain : List Json) (sources : Sources := []) :
    Except String (List Found) := do
  let inCalldata := ((← codeNodes out chain).flatMap (nodesOfType "VariableDeclaration")).filterMap fun v => do
    guard ((getStr v "storageLocation").toOption == some "calldata")
    (v.getObjValAs? Nat "id").toOption
  findInCode out chain (assemblyWritesIn inCalldata.contains · sources)

/-- The expressions in `j` that are pointers to internal functions with a calldata parameter or return value,
unless `isFunction` has the `id` of the function that the expression names and it is called right there. -/
partial def calldataPointersIn (isFunction : Nat → Bool) (j : Json) (sources : Sources := []) :
    List Found :=
  match j with
  | .arr a => a.toList.flatMap (calldataPointersIn isFunction · sources)
  | .obj members =>
    let type := ((j.getObjVal? "typeDescriptions" >>= (getStr · "typeIdentifier")).toOption).getD ""
    let isExpression := (getStr j "nodeType").toOption.any fun t =>
      t != "VariableDeclaration" && t != "FunctionTypeName"
    let own := if isExpression && type.startsWith "t_function_internal" && (type.splitOn "_calldata").length > 1
      then
        let name := (getStr j "name" <|> getStr j "memberName").toOption
        [(⟨name.getD "a function pointer", sources.at j⟩ : Found)]
      else []
    let isCall := (getStr j "nodeType").toOption == some "FunctionCall"
    own ++ members.toList.flatMap fun (k, v) =>
      let named := isCall && k == "expression" && (v.getObjValAs? Nat "referencedDeclaration").toOption.any isFunction
      -- the object of `x.f(...)` may have a pointer in it
      if named then
        ((v.getObjVal? "expression").toOption.map (calldataPointersIn isFunction · sources)).getD []
      else calldataPointersIn isFunction v sources
  | _ => []

/-- The pointers to internal functions with a calldata parameter or return value, in the code of a
contract with the given `lineage`. Inline assembly can give a function pointer the function of another
one, by its name or through memory or storage. A call then takes a number for a pointer into calldata,
or the arguments of the call for a struct with other members, whose types Solidity does not check. -/
def readCalldataPointers (out : Json) (chain : List Json) (sources : Sources := []) :
    Except String (List Found) := do
  let functions := ((← codeNodes out chain).flatMap (nodesOfType "FunctionDefinition")).filterMap fun f =>
    (f.getObjValAs? Nat "id").toOption
  findInCode out chain (calldataPointersIn functions.contains · sources)

/-- The blocks of inline assembly in the code of a contract with the given `lineage`. -/
def readAssembly (out : Json) (chain : List Json) (sources : Sources := []) :
    Except String (List Found) :=
  findInCode out chain fun j =>
    (nodesOfType "InlineAssembly" j).map fun b => ⟨"inline assembly", sources.at b⟩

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

/-- An entry of `storageLayout`, a variable or a member of a struct: itself, or its members if it is a
struct, with their paths and with slots counted from where the entry's are. -/
partial def readStorageEntry (types : Json) (e : Json) : Except String (List StorageEntry) := do
  let label ← getStr e "label"
  withContext s!"storageLayout entry `{label}`" do
    let t ← types.getObjVal? (← getStr e "type")
    let slot ← getDecimal e "slot"
    let offset ← (← e.getObjVal? "offset").getNat?
    if (t.getObjVal? "members").toOption.isSome then
      unless offset == 0 do throw s!"a struct at offset {offset}"
      (← getArr t "members").flatMapM fun m => do
        return (← readStorageEntry types m).map fun e =>
          { e with label := label ++ "." ++ e.label, slot := slot + e.slot }
    else
      return [{ label, typeLabel := ← getStr t "label", slot, offset,
                size := ← getDecimal t "numberOfBytes" }]

def readReported (c : Json) : Except String Reported := do
  let layout ← c.getObjVal? "storageLayout"
  -- `null` for a contract without state variables, whose `storage` is then empty.
  let types ← layout.getObjVal? "types"
  let storage ← (← getArr layout "storage").flatMapM (readStorageEntry types)
  let structs ← (if types.isNull then pure [] else getMembers layout "types") >>=
    List.filterMapM fun (_, t) => do
      if (t.getObjVal? "members").toOption.isNone then return none
      let members ← (← getArr t "members").flatMapM (readStorageEntry types)
      return some (← getStr t "label", ← getDecimal t "numberOfBytes", members)
  let methods ← (← getMembers (← c.getObjVal? "evm") "methodIdentifiers").mapM fun (sig, v) => do
    let s ← v.getStr?
    match hex? s with
    | some n => pure (sig, n)
    | none => throw s!"selector of `{sig}` is not hexadecimal: {s}"
  return { storage, methods, structs }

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
    let structs ← readStructs out sources
    let c ← (← (← out.getObjVal? "contracts").getObjVal? source).getObjVal? name
    return { source, name, decls := ← readDeclarations chain sources structs,
             constructorParams := readConstructorParams chain sources structs,
             unselected := ← readUnselected chain sources,
             calldataReads := ← readCalldataReads out chain sources,
             calldataWrites := ← readCalldataWrites out chain sources,
             calldataPointers := ← readCalldataPointers out chain sources,
             assembly := ← readAssembly out chain sources,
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
