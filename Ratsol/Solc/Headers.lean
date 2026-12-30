import Ratsol.Solc.StandardJson
import Ratsol.Spec.Skeleton

/-!
# Function headers, from the AST

`readHeaders` reads what a skeleton specification (`Ratsol.Spec.Skeleton`) shows of each function a
call can reach by selector, and what the interface of `Ratsol.Solc.StandardJson` leaves out: the
names of the parameters and the types of the return values.

The getter of a struct returns its members, without the mappings among them.

No theorem relies on it: a skeleton is checked against the interface like any other specification.
-/

namespace Ratsol.Solc

open Lean (Json)
open Ratsol.Abi Ratsol.Layout Ratsol.Spec

namespace Headers

private def getStr (j : Json) (k : String) : Except String String := do (← j.getObjVal? k).getStr?

private def getArr (j : Json) (k : String) : Except String (List Json) := do
  return (← (← j.getObjVal? k).getArr?).toList

/-- The type of the return parameter `p`, if a specification can describe it: a struct can be, if its
    members can. An `address payable` is returned as an `address`: the ABI does not tell them apart. -/
def returnType? (p : Json) (structs : Structs) : Option SolType := do
  let t ← (p.getObjVal? "typeDescriptions" >>= (getStr · "typeString")).toOption
  if t == "address payable" then return .address
  if let some t := SolType.ofElementaryName? t then return t
  let name ← (p.getObjVal? "typeName").toOption
  let t ← (typeOfTypeName name [] structs).toOption
  let needed ← (structsOfTypeName name structs).toOption
  guard ((expandTypes needed [t]).all (decide ·.IsValue))
  return t

/-- What a function with the return parameters `ps` returns. -/
def returned (ps : List Json) (structs : Structs := fun _ => none) : Except String Returned := do
  let types ← ps.mapM fun p => do getStr (← p.getObjVal? "typeDescriptions") "typeString"
  let names := ps.map fun p => (getStr p "name").toOption.getD ""
  match ps.mapM (returnType? · structs) with
  | none => return .other types (if names.all (· == "") then [] else names)
  | some [] => return .nothing
  | some [t] => return .one t (names.headD "")
  | some ts => return .several (ts.zip names)

/-- The parameters of the getter of a state variable whose type name is `j`, one for each key of a
    mapping, with the key's name if it has one, and what it returns. -/
partial def getter (j : Json) (structs : Structs := fun _ => none) :
    Except String (List (SolType × String) × Returned) := do
  if (← getStr j "nodeType") == "Mapping" then
    let key ← typeOfTypeName (← j.getObjVal? "keyType")
    let (params, value) ← getter (← j.getObjVal? "valueType") structs
    return ((key, ← getStr j "keyName") :: params, value)
  let t ← typeOfTypeName j [] structs
  match t, (← structsOfTypeName j structs).getLast? with
  | .struct _, some s =>
    match s.members.filter fun m => !m.type matches .mapping _ _ with
    | [m] => return ([], .one m.type)
    | ms => return ([], .several (ms.map fun m => (m.type, m.name)))
  | _, _ => return ([], .one t)

/-- The header of an `external` or `public` function, if `n` is one. -/
def function? (n : Json) (structs : Structs := fun _ => none) : Except String (Option Header) := do
  unless (← getStr n "nodeType") == "FunctionDefinition" do return none
  unless (← getStr n "kind") == "function" do return none
  unless ["external", "public"].contains (← getStr n "visibility") do return none
  let params ← (← getArr (← n.getObjVal? "parameters") "parameters").mapM fun p => do
    return (← typeOfTypeName (← p.getObjVal? "typeName") [] structs, ← getStr p "name")
  let returned ← returned (← getArr (← n.getObjVal? "returnParameters") "parameters") structs
  return some { name := ← getStr n "name", params, returned }

/-- The header of the getter of a `public` state variable, if `n` is one. A constant may have a type
    no variable in storage can have here, such as `string`. -/
def getter? (n : Json) (structs : Structs := fun _ => none) : Except String (Option Header) := do
  unless (← getStr n "nodeType") == "VariableDeclaration" do return none
  unless (← getStr n "visibility") == "public" do return none
  if (← getStr n "mutability") == "constant" then
    -- `n` is the constant, whose name is not one of the value
    let returned ← returned [n.setObjVal! "name" ""]
    return some { name := ← getStr n "name", params := [], returned }
  let (params, returned) ← getter (← n.getObjVal? "typeName") structs
  return some { name := ← getStr n "name", params, returned }

end Headers

/-- The functions of contract `name` of `source` that a call reaches by selector, inherited ones
included: the `external` and `public` functions, then the getters of the `public` state variables,
each the contract's own first, in declaration order. A function that another one overrides is left
out. -/
def readHeaders (out : Json) (source name : String) : Except String (List Header) := do
  let members ← (← lineage out source name).flatMapM (Headers.getArr · "nodes")
  let structs ← readStructs out
  let functions ← members.filterMapM (Headers.function? · structs)
  let getters ← members.filterMapM (Headers.getter? · structs)
  -- a variable can override a function, which is then the getter's
  let sig (h : Header) := (h.name, h.params.map (·.1))
  let kept := (functions.filter fun f => !getters.any (sig · == sig f)) ++ getters
  return kept.foldl (init := []) fun acc h => if acc.any (sig · == sig h) then acc else acc ++ [h]

end Ratsol.Solc
