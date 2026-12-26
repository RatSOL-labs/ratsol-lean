import Ratsol.Solc.StandardJson

/-!
# The constructs a contract is written with, by name and place

`ratsol verify` decides from the Yul `solc` writes whether a contract uses something that is not
supported (`Ratsol.Verify.Environment`), but the Yul names builtins: `sha256(x)` and a call through
an interface both show up as `gas` and `staticcall`. `constructs` finds what the source has instead,
with its place, and what it becomes in Yul, so that a reason can name what the user wrote.

It looks at the code that can run: the contract's own members except internal functions and
modifiers, and the functions and modifiers they refer to, in the contract, in libraries and among
free functions. The optimizer may still remove a construct found here, and what is found here
refuses nothing on its own.
-/

namespace Ratsol.Solc

open Lean (Json)

/-- A construct in the source, and the Yul it accounts for: builtins, `forLoop` and `recursion`. -/
structure Construct where
  found : Found
  yul : List String
  deriving Repr

/-- Stands for a loop among the names of Yul builtins. No Yul function can have this name, since it
    is a keyword. -/
def forLoop : String := "for"

/-- Stands for a function that calls itself, directly or through others, among the names of Yul
    builtins. No Yul identifier has a space. -/
def recursion : String := "a recursive function"

namespace Constructs

private def str? (j : Json) (k : String) : Option String := (j.getObjVal? k >>= Json.getStr?).toOption

private def arr (j : Json) (k : String) : List Json :=
  ((j.getObjVal? k >>= Json.getArr?).toOption.getD #[]).toList

private def nat? (j : Json) (k : String) : Option Nat := (j.getObjVal? k >>= Json.getNat?).toOption

/-- The `typeIdentifier` of an expression, such as `t_function_barecall_payable$_...`. -/
private def typeId (j : Json) : String :=
  ((j.getObjVal? "typeDescriptions").toOption.bind (str? · "typeIdentifier")).getD ""

/-- The elements or members of a JSON value. -/
private def children : Json → List Json
  | .arr a => a.toList
  | .obj members => members.toList.map (·.2)
  | _ => []

/-- What a call of a function of the type `t_function_<kind>_...` is, and its Yul. The builtin
    functions of Solidity have a kind each; `external` is a call through a contract's type, and
    `delegatecall` one of a library that is deployed on its own. -/
def callKinds : List (String × String × List String) := [
  ("external", "an external call", ["call", "staticcall", "gas", "extcodesize"]),
  ("delegatecall", "a call of a deployed library", ["delegatecall", "gas"]),
  ("barecall", "`call`", ["call", "gas"]),
  ("barestaticcall", "`staticcall`", ["staticcall", "gas"]),
  ("baredelegatecall", "`delegatecall`", ["delegatecall", "gas"]),
  ("transfer", "`transfer`", ["call", "gas"]), ("send", "`send`", ["call", "gas"]),
  ("creation", "`new`", ["create", "create2", "datasize", "dataoffset", "datacopy"]),
  ("selfdestruct", "`selfdestruct`", ["selfdestruct"]),
  ("sha256", "`sha256`", ["staticcall", "gas"]),
  ("ripemd160", "`ripemd160`", ["staticcall", "gas"]),
  ("ecrecover", "`ecrecover`", ["staticcall", "gas"]),
  ("gasleft", "`gasleft()`", ["gas"]), ("blockhash", "`blockhash`", ["blockhash"]),
  ("blobhash", "`blobhash`", ["blobhash"])]

/-- The members of `block`, `tx`, an address and `type(C)` that need more than the contract's own
    state: the start of the object's `typeIdentifier`, the member, its name in a reason, its Yul. -/
def members : List (String × String × String × List String) := [
  ("t_magic_block", "timestamp", "`block.timestamp`", ["timestamp"]),
  ("t_magic_block", "number", "`block.number`", ["number"]),
  ("t_magic_block", "chainid", "`block.chainid`", ["chainid"]),
  ("t_magic_block", "coinbase", "`block.coinbase`", ["coinbase"]),
  ("t_magic_block", "prevrandao", "`block.prevrandao`", ["prevrandao"]),
  ("t_magic_block", "difficulty", "`block.difficulty`", ["prevrandao"]),
  ("t_magic_block", "gaslimit", "`block.gaslimit`", ["gaslimit"]),
  ("t_magic_block", "basefee", "`block.basefee`", ["basefee"]),
  ("t_magic_block", "blobbasefee", "`block.blobbasefee`", ["blobbasefee"]),
  ("t_magic_transaction", "origin", "`tx.origin`", ["origin"]),
  ("t_magic_transaction", "gasprice", "`tx.gasprice`", ["gasprice"]),
  ("t_address", "balance", "`<address>.balance`", ["balance", "selfbalance"]),
  ("t_address", "code", "`<address>.code`", ["extcodesize", "extcodecopy"]),
  ("t_address", "codehash", "`<address>.codehash`", ["extcodehash"]),
  ("t_magic_meta_type", "creationCode", "`type(C).creationCode`",
    ["datasize", "dataoffset", "datacopy"]),
  ("t_magic_meta_type", "runtimeCode", "`type(C).runtimeCode`",
    ["datasize", "dataoffset", "datacopy"])]

/-- The loops of Solidity and of inline assembly. -/
def loops : List (String × String) := [
  ("ForStatement", "a `for` loop"), ("WhileStatement", "a `while` loop"),
  ("DoWhileStatement", "a `do`/`while` loop"), ("YulForLoop", "a `for` loop in assembly")]

/-- The names of the functions inline assembly calls in `j`. -/
partial def assemblyCalls (j : Json) : List String :=
  let own := if str? j "nodeType" == some "YulFunctionCall" then
      ((j.getObjVal? "functionName").toOption.bind (str? · "name")).toList
    else []
  own ++ (children j).flatMap assemblyCalls

/-- What the node `j` itself is, without the nodes in it. -/
def ofNode (j : Json) : Option (String × List String) := do
  let type ← str? j "nodeType"
  if let some name := loops.lookup type then return (name, [forLoop])
  match type with
  | "FunctionCall" =>
    let callee := (j.getObjVal? "expression").toOption.getD .null
    let kind := (((typeId callee).splitOn "t_function_")[1]?.getD "").takeWhile (· != '_')
    callKinds.lookup kind.toString
  | "MemberAccess" =>
    let object := typeId ((j.getObjVal? "expression").toOption.getD .null)
    let member ← str? j "memberName"
    let (_, _, found) ← members.find? fun (t, m, _) => object.startsWith t && m == member
    return found
  | "Identifier" =>
    guard (str? j "name" == some "this" && (typeId j).startsWith "t_contract")
    return ("`this`", ["address"])
  | "YulFunctionCall" =>
    let f ← (j.getObjVal? "functionName").toOption.bind (str? · "name")
    return (s!"`{f}` in assembly", [f])
  | "YulFunctionDefinition" =>
    let f ← str? j "name"
    guard ((assemblyCalls j).contains f)
    return (s!"the recursive assembly function `{f}`", [recursion])
  | _ => none

/-- The constructs in `j`, each with its node. -/
partial def inNode (j : Json) : List (Json × String × List String) :=
  if str? j "nodeType" == some "TryStatement" then
    -- the call belongs to the `try`; its arguments and the clauses are looked at as usual
    let call := (j.getObjVal? "externalCall").toOption.getD .null
    let yul := ((ofNode call).map (·.2)).getD []
    (j, "`try`/`catch`", yul) :: (children call ++ arr j "clauses").flatMap inNode
  else ((ofNode j).map fun c => (j, c)).toList ++ (children j).flatMap inNode

/-- The ids of what `j` refers to. An operator defined by the user has its `function`. -/
partial def references (j : Json) : List Nat :=
  (nat? j "referencedDeclaration").toList ++ (nat? j "function").toList ++
    (children j).flatMap references

/-- What can be reached from `start` over `next`, `start` included, each once. -/
partial def reachable {α : Type} [BEq α] (next : α → List α) (start : List α) : List α :=
  go start []
where
  go : List α → List α → List α
    | [], seen => seen.reverse
    | a :: todo, seen => if seen.contains a then go todo seen else go (next a ++ todo) (a :: seen)

/-- Whether `a` can be reached from itself over `next`, in one step or more. -/
def onCycle {α : Type} [BEq α] (next : α → List α) (a : α) : Bool :=
  (reachable next (next a)).contains a

/-- The functions and modifiers that the code of contract `name` of `source` may run, by id: those of
    the contract, of libraries, and free functions. -/
def definitions (out : Json) (source name : String) : List (Nat × Json) :=
  let isDefinition (n : Json) :=
    [some "FunctionDefinition", some "ModifierDefinition"].contains (str? n "nodeType")
  let sources := match out.getObjVal? "sources" with
    | .ok (.obj members) => members.toList
    | _ => []
  sources.flatMap fun (s, j) =>
    let nodes := ((j.getObjVal? "ast").toOption.map (arr · "nodes")).getD []
    let own := nodes.flatMap fun n =>
      if str? n "nodeType" != some "ContractDefinition" then [n]
      else if str? n "contractKind" == some "library" || (s == source && str? n "name" == some name)
      then arr n "nodes" else []
    (own.filter isDefinition).filterMap fun n => (nat? n "id").map (·, n)

/-- Whether a member of a contract runs without a reference to it: not a modifier, nor an internal
    function. A state variable has an initial value, and a constructor is `public` in the AST. -/
def runsByItself (n : Json) : Bool :=
  match str? n "nodeType" with
  | some "FunctionDefinition" => !["internal", "private"].contains ((str? n "visibility").getD "")
  | some "ModifierDefinition" => false
  | _ => true

end Constructs

open Constructs in
/-- The constructs in the code of contract `name` of `source` that can run, each once for every
    place, in the order of the source files and of the text. -/
def constructs (out : Json) (source name : String) (sources : Sources := []) : List Construct :=
  let ast := ((out.getObjVal? "sources" >>= (·.getObjVal? source)) >>= (·.getObjVal? "ast")).toOption
  let contract := ast.bind fun ast => (contractDefinition ast name).toOption
  let roots := ((contract.map (arr · "nodes")).getD []).filter runsByItself
  let defs := definitions out source name
  let next (id : Nat) : List Nat :=
    (((defs.lookup id).map references).getD []).filter fun i => defs.any (·.1 == i)
  let called := (reachable next ((roots.flatMap references).filter fun i => defs.any (·.1 == i)))
  let rootIds := roots.filterMap fun n => nat? n "id"
  let run := defs.filter fun (id, _) => called.contains id || rootIds.contains id
  let recursive := run.filterMap fun (id, n) =>
    if onCycle next id then
      some (n, s!"the recursive function `{(str? n "name").getD ""}`", [recursion])
    else none
  let other := roots.filter fun n => !(run.any fun (id, _) => nat? n "id" == some id)
  let found := recursive ++ (other ++ run.map (·.2)).flatMap inNode
  let position (j : Json) : Nat × Nat :=
    ((sources.locate j).map fun l => (l.file.id, l.offset)).getD (0, 0)
  let before (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)
  let sorted := (found.map fun (j, c) => (position j, j, c)).mergeSort fun a b => before a.1 b.1
  sorted.foldl (init := []) fun acc (_, j, name, yul) =>
    let f : Found := ⟨name, sources.at j⟩
    if acc.any (·.found == f) then acc else acc ++ [⟨f, yul⟩]

end Ratsol.Solc
