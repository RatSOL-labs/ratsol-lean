import Ratsol.Solc.StandardJson
import Lean.Data.Json.Elab

/-!
# Reading `solc`'s AST: what is accepted and what is rejected

Small hand-written AST fragments in the shape `solc` writes, run by `#guard` (evaluated when the
file is built). The real outputs of the examples are read by `lake exe crossCheck`; here, only their
constructors' parameters are.
-/

namespace RatsolTest.Solc.StandardJson

open Lean (Json)
open Ratsol.Abi Ratsol.Layout Ratsol.Solc SolType

def typeName (s : String) : Json :=
  json% {nodeType: "ElementaryTypeName", typeDescriptions: {typeString: $s}}

def mappingName (k v : Json) (s : String) : Json :=
  json% {nodeType: "Mapping", keyType: $k, valueType: $v, typeDescriptions: {typeString: $s}}

def var (name : String) (t : Json) (visibility := "public") (mutability := "mutable") : Json :=
  json% {nodeType: "VariableDeclaration", name: $name, visibility: $visibility,
    mutability: $mutability, typeName: $t}

def function (name : String) (params : List Json) (kind := "function") (visibility := "external")
    (returns : List Json := []) : Json :=
  let ps := Json.arr (params.map (fun t => json% {typeName: $t})).toArray
  let rs := Json.arr (returns.map (fun t => json% {typeName: $t})).toArray
  json% {nodeType: "FunctionDefinition", name: $name, kind: $kind, visibility: $visibility,
    parameters: {parameters: $ps}, returnParameters: {parameters: $rs}}

/-- A contract definition; `bases` are the ids of the contracts it inherits from, in the order of its
    linearization. -/
def contract (id : Nat) (name : String) (members : List Json) (bases : List Nat := [])
    (kind := "contract") (abstract := false) : Json :=
  let ms := Json.arr members.toArray
  let order := Lean.toJson (id :: bases)
  json% {nodeType: "ContractDefinition", id: $id, name: $name, contractKind: $kind,
    abstract: $abstract, linearizedBaseContracts: $order, nodes: $ms}

/-- An output whose sources `a.sol` and `b.sol` have the given nodes. -/
def output (a : List Json) (b : List Json := []) : Json :=
  let a := Json.arr a.toArray
  let b := Json.arr b.toArray
  json% {sources: {"a.sol": {ast: {nodes: $a}}, "b.sol": {ast: {nodes: $b}}}}

/-- What `f` reads from the contract `C` of `a.sol`. -/
def ofC {α : Type} (f : List Json → Except String α) (a : List Json) (b : List Json := []) :
    Except String α := do f (← lineage (output a b) "a.sol" "C")

/-- The declarations of a contract with the given members. -/
def declarations (members : List Json) (sources : Sources := []) : Except String Declarations :=
  ofC (readDeclarations · sources) [json% {nodeType: "PragmaDirective"}, contract 1 "C" members]

/-- The error message, if reading fails. -/
def error? (members : List Json) : Option String :=
  match declarations members with
  | .ok _ => none
  | .error e => some e

def mentions (e : Option String) (s : String) : Bool :=
  match e with
  | some e => (e.splitOn s).length > 1
  | none => false

def balances : Json := mappingName (typeName "address") (typeName "uint256") "mapping(address => uint256)"

-- Variables in order, with getters for the public ones, and external or public functions.
#guard match declarations ([var "low" (typeName "uint128"), var "keeper" (typeName "address")
    (visibility := "internal"), var "balances" balances, function "include" [typeName "uint128"],
    function "helper" [] (visibility := "internal"), function "" [] (kind := "constructor")
    (visibility := "public"), function "go" [typeName "bool", typeName "address"]
    (visibility := "public")]) with
  | .ok d =>
    d.vars == [⟨"low", uint 128⟩, ⟨"keeper", address⟩, ⟨"balances", mapping address (uint 256)⟩] &&
    (d.functions.map Function.signature)
      == ["low()", "balances(address)", "include(uint128)", "go(bool,address)"]
  | .error _ => false

-- `bytesN` and `uintN` of any width, as a variable and as a parameter.
#guard match declarations ([var "tag" (typeName "bytes4"), var "price" (typeName "uint96"),
    function "set" [typeName "bytes32", typeName "uint24"]]) with
  | .ok d => d.vars == [⟨"tag", fixedBytes 4⟩, ⟨"price", uint 96⟩] &&
    d.functions.map Function.signature == ["tag()", "price()", "set(bytes32,uint24)"]
  | .error _ => false

-- `intN` of any width, as a variable and as a parameter.
#guard match declarations ([var "pnl" (typeName "int256"), var "tick" (typeName "int24"),
    function "move" [typeName "int24", typeName "int256"]]) with
  | .ok d => d.vars == [⟨"pnl", int 256⟩, ⟨"tick", int 24⟩] &&
    d.functions.map Function.signature == ["pnl()", "tick()", "move(int24,int256)"]
  | .error _ => false

-- A constant is no variable in storage, whatever its type; a public one has a getter.
#guard match declarations ([var "LIMIT" (typeName "uint256") (mutability := "constant"),
    var "total" (typeName "uint256") (visibility := "private"),
    var "SCALE" (typeName "uint256") (visibility := "private") (mutability := "constant"),
    var "NAME" (typeName "string") (mutability := "constant")]) with
  | .ok d => d.vars == [⟨"total", uint 256⟩] &&
    d.functions.map Function.signature == ["LIMIT()", "NAME()"]
  | .error _ => false

-- Rejected: types outside the subset, wherever they appear.
#guard mentions (error? [var "x" (typeName "string")]) "type `string` is outside the supported subset"
#guard mentions (error? [var "x" (typeName "address payable")]) "outside the supported subset"
#guard mentions (error? [var "x" (typeName "uint")]) "outside the supported subset"
#guard mentions (error? [function "f" [typeName "bytes"]]) "function `f`"
#guard mentions (error? [var "m" (mappingName balances (typeName "bool")
  "mapping(mapping(address => uint256) => bool)")]) "outside the supported subset"
#guard mentions (error? [var "x" (json% {nodeType: "ArrayTypeName",
  typeDescriptions: {typeString: "uint256[]"}})]) "type `uint256[]` is outside the supported subset"

/-- The definition of the struct `C.name`, with the number `id`. -/
def structDefinition (id : Nat) (name : String) (members : List (String × Json)) : Json :=
  let ms := Json.arr (members.map fun (x, t) => json% {name: $x, typeName: $t}).toArray
  let full := "C." ++ name
  json% {nodeType: "StructDefinition", id: $id, canonicalName: $full, members: $ms}

/-- The struct with the definition `id`, as a type name. -/
def structName (id : Nat) (name : String) : Json :=
  let full := "struct C." ++ name
  json% {nodeType: "UserDefinedTypeName", referencedDeclaration: $id,
    typeDescriptions: {typeString: $full}}

/-- The declarations of a contract with the given members, which may use the structs among them. -/
def withStructs (members : List Json) : Except String Declarations := do
  let nodes := [contract 1 "C" members]
  let structs ← readStructs (output nodes)
  ofC (readDeclarations · [] structs) nodes

def position : Json :=
  structDefinition 10 "Position" [("amount", typeName "uint128"), ("range", structName 11 "Range")]
def range : Json := structDefinition 11 "Range" [("low", typeName "int24"), ("high", typeName "int24")]

-- A struct in storage, in a mapping and as a parameter: the struct it needs comes first.
#guard match withStructs [position, range, var "one" (structName 10 "Position"),
    var "positions" (mappingName (typeName "address") (structName 10 "Position") ""),
    function "open" [structName 10 "Position", typeName "bool"]] with
  | .ok d => d.vars == [⟨"one", struct "C.Position"⟩,
      ⟨"positions", mapping address (struct "C.Position")⟩] &&
    d.functions.map Function.signature
      == ["one()", "positions(address)", "open((uint128,(int24,int24)),bool)"] &&
    d.structs == [⟨"C.Range", [⟨"low", int 24⟩, ⟨"high", int 24⟩]⟩,
      ⟨"C.Position", [⟨"amount", uint 128⟩, ⟨"range", struct "C.Range"⟩]⟩]
  | .error _ => false

def structError? (members : List Json) : Option String :=
  match withStructs members with
  | .ok _ => none
  | .error e => some e

def named : Json := structDefinition 12 "Named" [("name", typeName "string")]
def linked : Json := structDefinition 13 "Linked"
  [("next", mappingName (typeName "address") (structName 13 "Linked") "")]

-- A struct that is only returned, next to a return value outside the subset.
#guard match withStructs [position, range, named,
    function "f" [] (returns := [structName 11 "Range", structName 12 "Named", typeName "string"])] with
  | .ok d => d.structs == [⟨"C.Range", [⟨"low", int 24⟩, ⟨"high", int 24⟩]⟩]
  | .error _ => false

-- Rejected: a struct with a member outside the subset, and one that contains itself. One that nothing
-- uses is not read.
#guard mentions (structError? [named, var "x" (structName 12 "Named")])
  "state variable `x`: struct `C.Named`: type `string` is outside the supported subset"
#guard mentions (structError? [linked, var "x" (structName 13 "Linked")]) "contains itself"
#guard (structError? [named, linked]).isNone
-- Rejected: a mapping in a parameter, even inside a struct.
#guard mentions (structError? [structDefinition 14 "Book" [("m", balances)],
  function "f" [structName 14 "Book"]]) "only value-type parameters"

-- An immutable is no variable in storage either, and is kept with the number of its declaration.
def immutable (name type : String) (id : Nat) (visibility := "public") : Json :=
  (var name (typeName type) visibility "immutable").setObjVal! "id" id

#guard match declarations ([immutable "cap" "uint128" 7,
    var "total" (typeName "uint256") (visibility := "private"),
    immutable "keeper" "address" 11 (visibility := "private")]) with
  | .ok d => d.vars == [⟨"total", uint 256⟩] &&
    d.immutables == [⟨"cap", uint 128, 7⟩, ⟨"keeper", address, 11⟩] &&
    d.functions.map Function.signature == ["cap()"]
  | .error _ => false
#guard mentions (error? [immutable "x" "contract IToken" 7]) "state variable `x`: type `contract IToken`"

-- Rejected: transient variables.
#guard mentions (error? [var "x" (typeName "uint256") (mutability := "transient")]) "transient"
-- The mutability `solc` 0.8.39 gives a transient variable is `mutable`.
#guard error? [json% {nodeType: "VariableDeclaration", name: "x", visibility: "private",
    mutability: "mutable", storageLocation: "transient", typeName: $(typeName "uint256")}]
  == some "state variable `x`: transient state variables are outside the supported subset"
-- `contract C layout at 10 { ... }`.
#guard match ofC readDeclarations [(contract 1 "C" []).setObjVal! "storageLayout"
    (json% {nodeType: "StorageLayoutSpecifier", baseSlotExpression: {value: "10"}})] with
  | .ok _ => false
  | .error e => (e.splitOn "layout at").length > 1

-- Rejected: what cannot be deployed, and a contract that is not there.
#guard match ofC readDeclarations [contract 1 "C" [] (abstract := true)] with
  | .ok _ => false
  | .error e => e == "`C` is an abstract contract, which cannot be deployed"
#guard match ofC readDeclarations [contract 1 "C" [] (kind := "interface")] with
  | .ok _ => false
  | .error e => e == "`C` is an interface, not a contract"
#guard (ofC readDeclarations [contract 1 "D" []]).toOption.isNone

/-! ## Inheritance -/

/-- `C is B`, `B is A`, `A is I`, with `A` in another source. -/
def inherited (c b a i : List Json) : List Json × List Json :=
  ([contract 3 "B" b [2, 1] (abstract := true), contract 4 "C" c [3, 2, 1]],
    [contract 1 "I" i (kind := "interface"), contract 2 "A" a [1] (abstract := true)])

-- Storage starts with the most basic contract; functions with the contract's own. A function counts
-- once, with those that override it, and so does one that a public variable overrides.
#guard
  let (a, b) := inherited
    [var "z" (typeName "bool"), function "f" [typeName "uint256"], function "own" []]
    [var "y" (typeName "address") (visibility := "private"), function "f" [typeName "uint256"],
      function "f" [typeName "bool"]]
    [var "x" (typeName "uint256"), var "y" (typeName "uint8") (visibility := "private"),
      function "g" [] (visibility := "public")]
    [function "x" [], function "f" [typeName "uint256"]]
  match ofC readDeclarations a b with
  | .ok d => d.vars == [⟨"x", uint 256⟩, ⟨"y", uint 8⟩, ⟨"y", address⟩, ⟨"z", bool⟩] &&
      d.functions.map Function.signature == ["z()", "f(uint256)", "own()", "f(bool)", "x()", "g()"]
  | .error _ => false

-- The immutables of base contracts count too, each with its own number, the most basic ones first.
#guard
  let (a, b) := inherited [immutable "cap" "uint128" 21]
    [immutable "self" "address" 22 (visibility := "private"), var "y" (typeName "address")]
    [immutable "self" "address" 23 (visibility := "private"), immutable "fee" "uint24" 24]
    [function "fee" []]
  match ofC readDeclarations a b with
  | .ok d => d.vars == [⟨"y", address⟩] &&
      d.immutables == [⟨"self", address, 23⟩, ⟨"fee", uint 24, 24⟩, ⟨"self", address, 22⟩,
        ⟨"cap", uint 128, 21⟩] &&
      d.functions.map Function.signature == ["cap()", "y()", "fee()"]
  | .error _ => false

-- What is outside the subset is so in a base contract too.
#guard
  let (a, b) := inherited [] [] [var "s" (typeName "string")] []
  match ofC readDeclarations a b with
  | .ok _ => false
  | .error e => e == "state variable `s`: type `string` is outside the supported subset"

-- A base contract that the output does not have.
#guard (ofC readDeclarations [contract 1 "C" [] [7]]).toOption.isNone

/-! ## The place of what is rejected -/

/-- `j` with a place at the start of the given line of `a.sol`. -/
def onLine (line : Nat) (j : Json) : Json :=
  let src := s!"{line - 1}:1:0"
  j.setObjVal! "src" src

/-- A file `a.sol` of nine empty lines. -/
def nineLines : Sources := [⟨0, "a.sol", some (String.ofList (List.replicate 9 '\n')).toUTF8⟩]

/-- The error message with its place, if reading fails. -/
def errorAt? (members : List Json) : Option String :=
  match declarations members nineLines with
  | .ok _ => none
  | .error e => some e

#guard errorAt? [onLine 2 (var "x" (onLine 3 (typeName "string")))]
  == some "state variable `x`: type `string` is outside the supported subset (a.sol:3)"
#guard errorAt? [var "m" (mappingName (typeName "address") (onLine 4 (typeName "string")) "")]
  == some "state variable `m`: type `string` is outside the supported subset (a.sol:4)"
#guard errorAt? [(onLine 5 (var "x" (typeName "uint256"))).setObjVal! "storageLocation" "transient"]
  == some "state variable `x`: transient state variables are outside the supported subset (a.sol:5)"
#guard errorAt? [function "f" [typeName "bool", onLine 6 (typeName "bytes")]]
  == some "function `f`: type `bytes` is outside the supported subset (a.sol:6)"

/-! ## The constructor's parameters -/

def constructor (params : List Json) : Json :=
  function "" params (kind := "constructor") (visibility := "public")

def constructorParams (members : List Json) : Except String (List SolType) :=
  ofC readConstructorParams [contract 1 "C" members]

/-- The error message, if reading the constructor's parameters fails. -/
def constructorError? (members : List Json) : Option String :=
  match constructorParams members with
  | .ok _ => none
  | .error e => some e

-- In order; the other members do not count, and no constructor is no parameter.
#guard (constructorParams [var "x" (typeName "uint256"), function "f" [typeName "bool"],
  constructor [typeName "uint128", typeName "address", typeName "bool"]]).toOption
    == some [uint 128, address, bool]
#guard (constructorParams [constructor []]).toOption == some []
#guard (constructorParams [function "f" [typeName "bool"], function "" [] (kind := "receive")]).toOption
  == some []

-- Rejected, with the type: parameters outside the subset.
#guard constructorError? [constructor [typeName "uint256", typeName "string"]]
  == some "constructor: type `string` is outside the supported subset"
#guard constructorError? [constructor [json% {nodeType: "ArrayTypeName",
  typeDescriptions: {typeString: "uint256[]"}}]]
  == some "constructor: type `uint256[]` is outside the supported subset"
#guard constructorError? [constructor [json% {nodeType: "UserDefinedTypeName",
  typeDescriptions: {typeString: "contract Token"}}]]
  == some "constructor: type `contract Token` is outside the supported subset"
#guard constructorError? [constructor [balances]]
  == some "constructor: only value-type parameters are in the supported subset"
-- Such a constructor does not stop the rest of the contract from being read.
#guard (error? [constructor [typeName "string"]]).isNone

-- The contract's own constructor counts, not that of a base contract.
#guard
  let (a, b) := inherited [constructor [typeName "bool"]] [constructor [typeName "uint256"]] [] []
  (ofC readConstructorParams a b).toOption == some [bool]
#guard
  let (a, b) := inherited [] [constructor []] [] []
  (ofC readConstructorParams a b).toOption == some []

/-- The parameters of the constructor of the one contract in `solc`'s output `text`. -/
def constructorOf (text : String) : Option (List SolType) :=
  match readContracts text with
  | .ok [c] => c.constructorParams.toOption
  | _ => none

-- The examples, from `solc`'s output.
#guard constructorOf (include_str "../Owner/Owner.json") == some []
#guard constructorOf (include_str "../Vault/Vault.json") == some []
#guard constructorOf (include_str "../Tally/Tally.json") == some [uint 256]
#guard constructorOf (include_str "../Token/Token.json") == some [uint 256]
#guard constructorOf (include_str "../Range/Range.json") == some [uint 128]

/-! ## `receive` and `fallback` -/

def unselected (members : List Json) : Option (List String) :=
  ((ofC readUnselected [contract 1 "C" members]).toOption).map (·.map (·.name))

#guard unselected [var "x" (typeName "uint256"), function "" [] (kind := "receive"),
  function "f" [], constructor [], function "" [] (kind := "fallback")] == some ["receive", "fallback"]
#guard unselected [function "" [] (kind := "fallback")] == some ["fallback"]
-- One that takes the calldata.
#guard unselected [function "" [typeName "bytes"] (kind := "fallback")] == some ["fallback(bytes)"]
-- Only the kind counts, not the name: Solidity warns about `function fallback()`, but accepts it.
#guard unselected [function "receive" [], function "fallback" [], constructor []] == some []
#guard unselected [] == some []
#guard (ofC (readUnselected · nineLines) [contract 1 "C" [onLine 3 (function "" [] (kind := "receive"))]]).toOption
  == some [⟨"receive", " (a.sol:3)"⟩]
-- An inherited one counts, unless it is overridden.
#guard
  let (a, b) := inherited [onLine 2 (function "" [] (kind := "fallback"))]
    [onLine 3 (function "" [] (kind := "receive"))] [onLine 4 (function "" [] (kind := "fallback"))] []
  (ofC (readUnselected · nineLines) a b).toOption
    == some [⟨"fallback", " (a.sol:2)"⟩, ⟨"receive", " (a.sol:3)"⟩]

/-! ## Calldata read besides the parameters -/

def member (type name : String) : Json :=
  json% {nodeType: "MemberAccess", memberName: $name,
    expression: {nodeType: "Identifier", typeDescriptions: {typeIdentifier: $type}}}

def msgData : Json := member "t_magic_message" "data"

def assembly (builtin : String) : Json :=
  json% {nodeType: "InlineAssembly", AST: {nodeType: "YulBlock", statements: [
    {nodeType: "YulAssignment", value: {nodeType: "YulFunctionCall", arguments: [],
      functionName: {nodeType: "YulIdentifier", name: $builtin}}}]}}

def body (statements : List Json) : Json :=
  let ss := Json.arr statements.toArray
  json% {nodeType: "FunctionDefinition", body: {nodeType: "Block", statements: $ss}}

/-- What contract `C` of `a.sol` reads calldata with, for the top-level nodes of `a.sol` and `b.sol`. -/
def calldataReads (a : List Json) (b : List Json := []) : Option (List String) :=
  (ofC (readCalldataReads (output a b) · nineLines) a b).toOption.map (·.map (·.render))

#guard calldataReads [contract 1 "C" [body [msgData, assembly "calldatasize",
    assembly "calldataload", assembly "calldatacopy", msgData]]]
  == some ["msg.data", "calldatasize", "calldataload", "calldatacopy"]
-- Each place counts once.
#guard calldataReads [contract 1 "C" [body [onLine 2 msgData, onLine 4 msgData,
    onLine 4 msgData]]] == some ["msg.data (a.sol:2)", "msg.data (a.sol:4)"]
-- Other members of `msg`, a member called `data` of something else, and other builtins.
#guard calldataReads [contract 1 "C" [body [member "t_magic_message" "sender",
    member "t_struct$_S_$1_storage" "data", assembly "caller"]]] == some []
-- Free functions and libraries count, in any source; other contracts do not.
#guard calldataReads [contract 1 "C" []] [body [msgData]] == some ["msg.data"]
#guard calldataReads [contract 1 "C" [], contract 2 "L" [body [msgData]] (kind := "library")]
  == some ["msg.data"]
#guard calldataReads [contract 1 "C" [], contract 2 "D" [body [msgData]]]
  [contract 3 "C" [body [msgData]]] == some []
-- Those the contract inherits from do.
#guard calldataReads [contract 1 "C" [] [2]] [contract 2 "D" [body [msgData]]] == some ["msg.data"]

/-! ## Calldata pointers -/

/-- The declaration of a local variable. -/
def localVar (id : Nat) (location : String) : Json :=
  json% {nodeType: "VariableDeclaration", id: $id, name: "x", storageLocation: $location}

/-- `assembly { <names> := f() }`, where each name is at a place of its own, and those with a declaration are
variables of Solidity. -/
def assigns (names : List (String × Option Nat)) : Json :=
  let place (i : Nat) := s!"{i}:1:0"
  let variables := Json.arr (names.zipIdx.map fun ((n, _), i) =>
    let src := place i
    json% {nodeType: "YulIdentifier", name: $n, src: $src}).toArray
  let references := Json.arr (names.zipIdx.filterMap fun ((_, d), i) => d.map fun d =>
    let src := place i
    json% {declaration: $d, isOffset: false, isSlot: false, src: $src, valueSize: 1}).toArray
  json% {nodeType: "InlineAssembly", externalReferences: $references, AST: {nodeType: "YulBlock",
    statements: [{nodeType: "YulAssignment", variableNames: $variables,
      value: {nodeType: "YulFunctionCall", arguments: [],
        functionName: {nodeType: "YulIdentifier", name: "f"}}}]}}

/-- What `read` finds in contract `C` of `a.sol`, for the top-level nodes of `a.sol` and `b.sol`. -/
def finds (read : Json → List Json → Except String (List Found)) (a : List Json) (b : List Json := []) :
    Option (List String) :=
  (ofC (read (output a b)) a b).toOption.map (·.map (·.name))

def writes (a : List Json) (b : List Json := []) := finds readCalldataWrites a b

#guard writes [contract 1 "C" [body [localVar 5 "calldata", assigns [("x.offset", some 5)],
  assigns [("x.length", some 5)], assigns [("x", some 5)]]]] == some ["x.offset", "x.length", "x"]
-- One of several, and next to a variable of the assembly's own with the same declaration nowhere.
#guard writes [contract 1 "C" [body [localVar 5 "calldata", assigns [("z", none), ("x", some 5)]]]]
  == some ["x"]
-- Other variables may be set.
#guard writes [contract 1 "C" [body [localVar 5 "default", localVar 6 "memory", localVar 7 "storage",
  assigns [("a", some 5), ("b", some 6), ("c.slot", some 7), ("d", none)]]]] == some []
-- In a base contract, a modifier, a library and a free function; not in another contract.
#guard writes [contract 1 "C" [] [2]]
  [contract 2 "D" [body [localVar 5 "calldata", assigns [("x", some 5)]]]] == some ["x"]
#guard writes [contract 1 "C" [(body [localVar 5 "calldata", assigns [("x", some 5)]]).setObjVal! "nodeType"
  "ModifierDefinition"]] == some ["x"]
#guard writes [contract 1 "C" []] [contract 2 "L" [body [localVar 5 "calldata", assigns [("x", some 5)]]]
  (kind := "library")] == some ["x"]
#guard writes [contract 1 "C" []] [body [localVar 5 "calldata", assigns [("x", some 5)]]] == some ["x"]
#guard writes [contract 1 "C" []] [contract 2 "D" [body [localVar 5 "calldata", assigns [("x", some 5)]]]]
  == some []

/-- The name of the function or variable with the declaration `id`, of a function type. -/
def reference (name : String) (id : Nat) (type := "t_function_internal_pure$_t_struct$_S_$3_calldata_ptr_$returns$__$") :
    Json :=
  json% {nodeType: "Identifier", name: $name, referencedDeclaration: $id,
    typeDescriptions: {typeIdentifier: $type}}

def callOf (f : Json) (args : List Json := []) : Json :=
  let args := Json.arr args.toArray
  json% {nodeType: "FunctionCall", expression: $f, arguments: $args,
    typeDescriptions: {typeIdentifier: "t_uint256"}}

/-- What is found next to the function `g`, whose declaration is 9. -/
def pointers (statements : List Json) : Option (List String) :=
  finds readCalldataPointers [contract 1 "C" [(body []).setObjVal! "id" (9 : Nat), body statements]]

-- A function that is called by its name is no pointer.
#guard pointers [callOf (reference "g" 9)] == some []
#guard pointers [callOf (reference "g" 9) [callOf (reference "g" 9)]] == some []
-- A function used as a value is, as an argument too, and so is a variable that is called.
#guard pointers [reference "g" 9] == some ["g"]
#guard pointers [callOf (reference "g" 9) [reference "g" 9]] == some ["g"]
#guard pointers [callOf (reference "f" 5)] == some ["f"]
#guard pointers [callOf (json% {nodeType: "IndexAccess", typeDescriptions:
  {typeIdentifier: "t_function_internal_pure$__$returns$_t_bytes_calldata_ptr_$"}})] == some ["a function pointer"]
-- Pointers to functions without calldata are not looked for.
#guard pointers [reference "f" 5 "t_function_internal_pure$_t_uint256_$returns$_t_uint256_$"] == some []

#guard finds readAssembly [contract 1 "C" [body [assembly "caller"]], contract 2 "D" [body [assembly "caller"]]]
  == some ["inline assembly"]

/-! ## Events -/

def event (id : Nat) (name topic : String) (params : List (Json × Bool)) (anonymous := false) :
    Json :=
  let ps := Json.arr (params.map fun (t, i) => json% {typeName: $t, indexed: $i}).toArray
  json% {nodeType: "EventDefinition", id: $id, name: $name, eventSelector: $topic,
    anonymous: $anonymous, parameters: {parameters: $ps}}

/-- Contract `C`, which can emit the events with the ids `used`. -/
def emitter (used : List Nat) (members : List Json) : Json :=
  (contract 1 "C" members).setObjVal! "usedEvents" (Lean.toJson used)

def events (a : List Json) (b : List Json := []) : Except String (List Event) :=
  ofC (readEvents (output a b)) a b

-- Its own, one of a library and one at the file level, in the order `solc` gives them; the others are
-- not read.
#guard (events
    [emitter [5, 7, 6] [event 5 "Paid" "0a" [(typeName "address", true), (typeName "uint8", false)]],
      event 6 "Free" "ff" [] (anonymous := true)]
    [contract 2 "L" [event 7 "Text" "0b" [(typeName "string", false)], event 8 "Unused" "0c" []]
      (kind := "library")]).toOption
  == some [⟨"Paid", [⟨some .address, true⟩, ⟨some (uint 8), false⟩], false, 10⟩,
    ⟨"Text", [⟨none, false⟩], false, 11⟩, ⟨"Free", [], true, 255⟩]
-- The same event declared twice, as by a contract and an interface, is one.
#guard ((events [emitter [5, 6] [event 5 "Reset" "0a" [], event 6 "Reset" "0a" []]]).toOption.map
  (·.length)) == some 1
#guard (events [emitter [9] []]).toOption.isNone
#guard (events [emitter [5] [event 5 "Reset" "0x" []]]).toOption.isNone

-- `solc`'s output for a contract without state variables.
#guard match readReported (json% {storageLayout: {storage: [], types: null},
    evm: {methodIdentifiers: {"f()": "26121ff0"}}}) with
  | .ok r => r.storage.isEmpty && r.methods == [("f()", 0x26121ff0)]
  | .error _ => false

#guard hex? "84a63757" == some 0x84a63757
#guard hex? "84A63757" == none
#guard hex? "" == none
#guard decimal? "12" == some 12
#guard decimal? "-1" == none
#guard decimal? "1_0" == none
#guard decimal? "+1" == none

end RatsolTest.Solc.StandardJson
