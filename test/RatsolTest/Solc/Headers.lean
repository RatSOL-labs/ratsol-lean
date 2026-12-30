import Ratsol.Solc.Headers
import Ratsol.Spec.Resolve
import Lean.Data.Json.Elab

/-!
# Function headers from `solc`'s output

The skeletons of the seven examples, from the snapshots of `solc`'s output, check against the
contracts' interfaces; and the parts of a header the examples do not have.
-/

namespace RatsolTest.Solc.Headers

open Lean (Json)
open Ratsol.Abi Ratsol.Layout Ratsol.Solc Ratsol.Spec

/-- The skeleton of contract `name`, the only one with that name in `text`, checked against its
    interface; the signatures it specifies, in order. -/
def specified (text name : String) : Except String (List String) := do
  let out ← Json.parse text
  let some (source, _) := (← contractNames out).find? (·.2 == name) | throw s!"no contract {name}"
  let c ← readContract out source name
  -- the selectors do not matter here, and computing them needs the native keccak256
  let iface : Interface :=
    { contract := name
      vars := c.decls.vars
      selectors := (c.decls.functions.map (·.signature)).zipIdx
      unselected := [] }
  let headers ← readHeaders out source name
  let checked ← checkText iface (skeleton source name (iface.vars.map (·.name)) headers)
  return checked.functions.map fun f => signature f.name (f.params.map (·.type))

def specifies (text name : String) (sigs : List String) : Bool :=
  match specified text name with
  | .ok s => s == sigs
  | .error _ => false

-- functions first, then getters
#guard specifies (include_str "../Owner/Owner.json") "Owner" ["setOwner(address)", "owner()"]
#guard specifies (include_str "../Vault/Vault.json") "Vault"
  ["deposit()", "withdraw(uint256)", "balances(address)"]
#guard specifies (include_str "../Tally/Tally.json") "Tally"
  ["add(uint256)", "counts(address)", "total()", "cap()"]
#guard specifies (include_str "../Token/Token.json") "Token"
  ["transfer(address,uint256)", "balanceOf(address)", "totalSupply()"]
#guard specifies (include_str "../Range/Range.json") "Range"
  ["include(uint128)", "setFrozen(bool)", "low()", "high()", "keeper()", "frozen()"]
#guard specifies (include_str "../Listing/Listing.json") "Listing"
  ["raise(uint96)", "extend(uint64)", "describe(bytes4,bytes32)", "isTagged(bytes4)", "seller()",
    "price()", "expiry()", "extensions()", "tag()", "terms()"]
-- `receive` and `fallback` have no selector
#guard specifies (include_str "../Receiver/Receiver.json") "Receiver"
  ["received()", "fallbackCalls()"]

/-- An elementary type name, as in the AST. -/
def elementary (t : String) : Json :=
  json% {nodeType: "ElementaryTypeName", typeDescriptions: {typeString: $t}}

/-- A mapping type name, with the name of its key (`""` if it has none). -/
def mapping (keyName : String) (key value : Json) : Json :=
  json% {nodeType: "Mapping", keyName: $keyName, keyType: $key, valueType: $value}

/-- A nested mapping's getter takes each key in turn, with its name if it has one. -/
def allowance : Json := json% {nodeType: "VariableDeclaration", name: "allowance",
  visibility: "public", mutability: "mutable",
  typeName: $(mapping "owner" (elementary "address")
    (mapping "" (elementary "address") (elementary "uint256")))}

#guard (Headers.getter? allowance).toOption ==
  some (some ⟨"allowance", [(.address, "owner"), (.address, "")], .one (.uint 256)⟩)

/-- A public constant, as in the AST. -/
def constant (type : String) : Json := json% {nodeType: "VariableDeclaration", name: "X",
  visibility: "public", mutability: "constant", typeName: $(elementary type),
  typeDescriptions: {typeString: $type}}

#guard (Headers.getter? (constant "uint256")).toOption == some (some ⟨"X", [], .one (.uint 256)⟩)
#guard (Headers.getter? (constant "string")).toOption == some (some ⟨"X", [], .other ["string"]⟩)

/-- A function with one parameter, as in the AST. -/
def function (name type parameter : String) : Json := json% {nodeType: "FunctionDefinition",
  name: $name, kind: "function", visibility: "public", returnParameters: {parameters: []},
  parameters: {parameters: [{name: $parameter, typeName: $(elementary type)}]}}

-- Inherited functions follow the contract's own; an overridden one is left out.
#guard
  let out : Json := json% {sources: {"a.sol": {ast: {nodes: [
    {nodeType: "ContractDefinition", id: 1, name: "B", linearizedBaseContracts: [1],
      nodes: [$(constant "bool"), $(function "f" "bool" "a"), $(function "g" "bool" "b")]},
    {nodeType: "ContractDefinition", id: 2, name: "C", linearizedBaseContracts: [2, 1],
      nodes: [$(function "g" "bool" "c"), $(function "f" "uint8" "d")]}]}}}}
  (readHeaders out "a.sol" "C").toOption == some [⟨"g", [(.bool, "c")], .nothing⟩,
    ⟨"f", [(.uint 8, "d")], .nothing⟩, ⟨"f", [(.bool, "a")], .nothing⟩, ⟨"X", [], .one .bool⟩]

def returnParameter (t : String) : Json := json% {typeDescriptions: {typeString: $t}}

#guard (Headers.returned []).toOption == some .nothing
#guard (Headers.returned [returnParameter "bool"]).toOption == some (.one .bool)
#guard (Headers.returned [returnParameter "bytes4"]).toOption == some (.one (.fixedBytes 4))
#guard (Headers.returned [returnParameter "address payable"]).toOption == some (.one .address)
#guard (Headers.returned [returnParameter "string memory"]).toOption ==
  some (.other ["string memory"])
#guard (Headers.returned [returnParameter "uint256", returnParameter "string memory"]).toOption ==
  some (.other ["uint256", "string memory"])
#guard (Headers.returned [(returnParameter "uint256").setObjVal! "name" "a",
    (returnParameter "address payable").setObjVal! "name" ""]).toOption ==
  some (.several [(.uint 256, "a"), (.address, "")])
-- a single value and those a specification cannot describe keep their names too
#guard (Headers.returned [(returnParameter "uint256").setObjVal! "name" "a"]).toOption == some (.one (.uint 256) "a")
#guard (Headers.returned [(returnParameter "string memory").setObjVal! "name" "a",
    (returnParameter "bool").setObjVal! "name" ""]).toOption == some (.other ["string memory", "bool"] ["a", ""])

/-! ## Structs -/

/-- `C.Limits`, with a mapping among its members, and `C.Flag`, with a single member. -/
def structs : Structs
  | 1 => some (.ok [⟨"C.Limits", [⟨"cap", .uint 128⟩, ⟨"used", .mapping .address .bool⟩, ⟨"open", .bool⟩]⟩])
  | 2 => some (.ok [⟨"C.Flag", [⟨"on", .bool⟩]⟩])
  | _ => none

def structName (id : Nat) (name : String) : Json := json% {nodeType: "UserDefinedTypeName",
  referencedDeclaration: $id, typeDescriptions: {typeString: $("struct " ++ name)}}

def structVar (type : Json) : Json := json% {nodeType: "VariableDeclaration", name: "x",
  visibility: "public", mutability: "mutable", typeName: $type}

-- a getter returns the members, without the mappings: one of them as a value without a name
#guard (Headers.getter? (structVar (mapping "who" (elementary "address") (structName 1 "C.Limits")))
    structs).toOption ==
  some (some ⟨"x", [(.address, "who")], .several [(.uint 128, "cap"), (.bool, "open")]⟩)
#guard (Headers.getter? (structVar (structName 2 "C.Flag")) structs).toOption ==
  some (some ⟨"x", [], .one .bool⟩)

def structReturn (id : Nat) (name : String) : Json := json% {name: "",
  typeDescriptions: {typeString: $("struct " ++ name ++ " memory")}, typeName: $(structName id name)}

-- a struct can be described if its members can
#guard (Headers.returned [structReturn 2 "C.Flag"] structs).toOption == some (.one (.struct "C.Flag"))
#guard (Headers.returned [structReturn 1 "C.Limits"] structs).toOption ==
  some (.other ["struct C.Limits memory"])

end RatsolTest.Solc.Headers
