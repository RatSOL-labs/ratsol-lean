import Ratsol.Solc.StandardJson
import Ratsol.Spec.Skeleton

/-!
# Function headers, from the AST

`readHeaders` reads what a skeleton specification (`Ratsol.Spec.Skeleton`) shows of each function a
call can reach by selector, and what the interface of `Ratsol.Solc.StandardJson` leaves out: the
names of the parameters and the types of the return values.

No theorem relies on it: a skeleton is checked against the interface like any other specification.
-/

namespace Ratsol.Solc

open Lean (Json)
open Ratsol.Abi Ratsol.Spec

namespace Headers

private def getStr (j : Json) (k : String) : Except String String := do (← j.getObjVal? k).getStr?

private def getArr (j : Json) (k : String) : Except String (List Json) := do
  return (← (← j.getObjVal? k).getArr?).toList

/-- What a function with the return parameters `ps` returns. An `address payable` is returned as an
    `address`: the ABI does not tell them apart. -/
def returned (ps : List Json) : Except String Returned := do
  let types ← ps.mapM fun p => do getStr (← p.getObjVal? "typeDescriptions") "typeString"
  match types with
  | [] => return .nothing
  | ["address payable"] => return .one .address
  | [t] => return match SolType.ofElementaryName? t with
    | some t => .one t
    | none => .other [t]
  | ts => return .other ts

/-- The parameters of the getter of a state variable whose type name is `j`, one for each key of a
    mapping, with the key's name if it has one, and the type of the value it returns. -/
partial def getter (j : Json) : Except String (List (SolType × String) × SolType) := do
  if (← getStr j "nodeType") == "Mapping" then
    let key ← typeOfTypeName (← j.getObjVal? "keyType")
    let (params, value) ← getter (← j.getObjVal? "valueType")
    return ((key, ← getStr j "keyName") :: params, value)
  else return ([], ← typeOfTypeName j)

/-- The header of an `external` or `public` function, if `n` is one. -/
def function? (n : Json) : Except String (Option Header) := do
  unless (← getStr n "nodeType") == "FunctionDefinition" do return none
  unless (← getStr n "kind") == "function" do return none
  unless ["external", "public"].contains (← getStr n "visibility") do return none
  let params ← (← getArr (← n.getObjVal? "parameters") "parameters").mapM fun p => do
    return (← typeOfTypeName (← p.getObjVal? "typeName"), ← getStr p "name")
  let returned ← returned (← getArr (← n.getObjVal? "returnParameters") "parameters")
  return some { name := ← getStr n "name", params, returned }

/-- The header of the getter of a `public` state variable, if `n` is one. A constant may have a type
    no variable in storage can have here, such as `string`. -/
def getter? (n : Json) : Except String (Option Header) := do
  unless (← getStr n "nodeType") == "VariableDeclaration" do return none
  unless (← getStr n "visibility") == "public" do return none
  if (← getStr n "mutability") == "constant" then
    return some { name := ← getStr n "name", params := [], returned := ← returned [n] }
  let (params, value) ← getter (← n.getObjVal? "typeName")
  return some { name := ← getStr n "name", params, returned := .one value }

end Headers

/-- The functions of contract `name` of `source` that a call reaches by selector: the `external` and
`public` functions, then the getters of the `public` state variables, each in declaration order. -/
def readHeaders (out : Json) (source name : String) : Except String (List Header) := do
  let ast ← (← (← out.getObjVal? "sources").getObjVal? source).getObjVal? "ast"
  let defs := (← Headers.getArr ast "nodes").filter fun n =>
    (Headers.getStr n "nodeType").toOption == some "ContractDefinition" &&
      (Headers.getStr n "name").toOption == some name
  let [c] := defs | throw s!"expected one contract `{name}` in the AST, found {defs.length}"
  let members ← Headers.getArr c "nodes"
  return (← members.filterMapM Headers.function?) ++ (← members.filterMapM Headers.getter?)

end Ratsol.Solc
