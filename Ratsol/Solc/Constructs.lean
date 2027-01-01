import Ratsol.Solc.StandardJson

/-!
# The constructs a contract is written with, by name and place

`ratsol verify` decides from the Yul `solc` writes whether a contract uses something that is not
supported (`Ratsol.Verify.Environment`), but the Yul names builtins: `sha256(x)` and a call through
an interface both show up as `gas` and `staticcall`. `constructs` finds what the source has instead,
with its place, and what it becomes in Yul, so that a reason can name what the user wrote.

It looks at the code that can run: the contract's own members except internal functions, modifiers
and constants that are not public, and the functions, modifiers and constants they refer to, in the
contract, in the contracts it inherits from, in libraries and outside contracts. A call of a virtual
function runs the one that overrides it (`Dispatch`). It keeps apart what the creation code runs, from the
constructor and the initial values of variables, and what the runtime code runs, from the other
functions and the getters of public constants. The optimizer may still remove a construct found here,
and what is found here refuses nothing on its own.
-/

namespace Ratsol.Solc

open Lean (Json)

/-- A construct in the source, and the Yul it accounts for: builtins, `forLoop`, `recursion` and `newArray`. -/
structure Construct where
  found : Found
  yul : List String
  /-- Whether the creation code can run it. -/
  creation : Bool := true
  /-- Whether the runtime code can run it. -/
  runtime : Bool := true
  deriving Repr

/-- Stands for a loop among the names of Yul builtins. No Yul function can have this name, since it
    is a keyword. -/
def forLoop : String := "for"

/-- Stands for a function that calls itself, directly or through others, among the names of Yul
    builtins. No Yul identifier has a space. -/
def recursion : String := "a recursive function"

/-- Stands for memory for a new array, whose length the source gives, among the names of Yul builtins. -/
def newArray : String := "a new array"

/-- The builtin for the address of a library that is deployed on its own. -/
def linkerSymbol : String := "linkersymbol"

namespace Constructs

/-- The member `k` of `j`, if it is a string. -/
def str? (j : Json) (k : String) : Option String := (j.getObjVal? k >>= Json.getStr?).toOption

/-- The elements of the member `k` of `j`, none if it is not an array. -/
def arr (j : Json) (k : String) : List Json :=
  ((j.getObjVal? k >>= Json.getArr?).toOption.getD #[]).toList

/-- The member `k` of `j`, if it is a natural number. -/
def nat? (j : Json) (k : String) : Option Nat := (j.getObjVal? k >>= Json.getNat?).toOption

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
    `delegatecall` one of a library that is deployed on its own. With `returndatacopy`, `solc` reads what
    a call returned, and passes on the reason if it failed. -/
def callKinds : List (String × String × List String) := [
  ("external", "an external call", ["call", "staticcall", "gas", "extcodesize", "returndatacopy"]),
  ("delegatecall", "a call of a deployed library", ["delegatecall", "gas", linkerSymbol, "returndatacopy"]),
  ("barecall", "`call`", ["call", "gas", "returndatacopy"]),
  ("barestaticcall", "`staticcall`", ["staticcall", "gas", "returndatacopy"]),
  ("baredelegatecall", "`delegatecall`", ["delegatecall", "gas", "returndatacopy"]),
  ("transfer", "`transfer`", ["call", "gas", "returndatacopy"]), ("send", "`send`", ["call", "gas"]),
  ("creation", "`new`", ["create", "create2", "datasize", "dataoffset", "datacopy", "returndatacopy"]),
  ("objectcreation", "`new` for an array", [newArray]),
  ("selfdestruct", "`selfdestruct`", ["selfdestruct"]),
  ("sha256", "`sha256`", ["staticcall", "gas", "returndatacopy"]),
  ("ripemd160", "`ripemd160`", ["staticcall", "gas", "returndatacopy"]),
  ("ecrecover", "`ecrecover`", ["staticcall", "gas", "returndatacopy"]),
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
  | "YulFunctionCall" =>
    let f ← (j.getObjVal? "functionName").toOption.bind (str? · "name")
    return (s!"`{f}` in assembly", [f])
  | _ => none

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

/-- The functions defined in `j`, the root of an inline assembly block, with their nodes. -/
partial def assemblyFunctions (j : Json) : List (String × Json) :=
  let own := if str? j "nodeType" == some "YulFunctionDefinition" then
      ((str? j "name").map (·, j)).toList
    else []
  own ++ (children j).flatMap assemblyFunctions

/-- The constructs in `j`, each with its node. -/
partial def inNode (j : Json) : List (Json × String × List String) :=
  if str? j "nodeType" == some "TryStatement" then
    -- the call belongs to the `try`; its arguments and the clauses are looked at as usual
    let call := (j.getObjVal? "externalCall").toOption.getD .null
    let yul := ((ofNode call).map (·.2)).getD []
    (j, "`try`/`catch`", yul) :: (children call ++ arr j "clauses").flatMap inNode
  else
    let recursive := if str? j "nodeType" == some "InlineAssembly" then
        let functions := assemblyFunctions j
        let next (f : String) := ((functions.lookup f).map assemblyCalls).getD []
        (functions.filter fun (f, _) => onCycle next f).map fun (f, n) =>
          (n, s!"the recursive assembly function `{f}`", [recursion])
      else []
    recursive ++ ((ofNode j).map fun c => (j, c)).toList ++ (children j).flatMap inNode

/-- How a contract finds the function or modifier that runs: the functions and modifiers of its
    lineage that can override or be overridden, the most derived contract first, each contract with
    its id. -/
abbrev Dispatch := List (Nat × List Json)

/-- What a function or modifier has in common with those it overrides: what it is, its name and its
    parameters' types, without their data location, which an override may change. The constructor,
    `receive` and `fallback` all have the name `""`, so only `kind` tells them apart. -/
def overrideKey (n : Json) : Option String × Option String × Option String × List String :=
  let params := ((n.getObjVal? "parameters").toOption.map (arr · "parameters")).getD []
  let type (p : Json) : String :=
    let t := ((p.getObjVal? "typeDescriptions").toOption.bind (str? · "typeString")).getD ""
    ((t.splitOn " memory").head!.splitOn " calldata").head!
  (str? n "nodeType", str? n "kind", str? n "name", params.map type)

/-- The `Dispatch` of a contract with the given lineage. Private functions neither override nor are
    overridden. -/
def dispatch (chain : List Json) : Dispatch :=
  chain.map fun c => ((nat? c "id").getD 0, (arr c "nodes").filter fun n =>
    ["FunctionDefinition", "ModifierDefinition"].contains ((str? n "nodeType").getD "") &&
      str? n "visibility" != some "private")

/-- The most derived function or modifier that overrides `n`, whose id is `id`, or `id` itself. `d` may
    be the rest of a dispatch, to look in some of the contracts only. -/
def overriding (d : Dispatch) (n : Json) (id : Nat) : Nat :=
  if str? n "visibility" == some "private" then id
  else (((d.flatMap (·.2)).find? (overrideKey · == overrideKey n)).bind (nat? · "id")).getD id

/-- The function or modifier that a reference to the declaration `id` in `j` runs. A name alone runs
    the most derived one; `super.f` in the contract `C` the next one after `C`; `Base.f` the one it
    names. -/
def Dispatch.resolve (d : Dispatch) (j : Json) (id : Nat) : Nat :=
  let object := ((j.getObjVal? "expression").toOption.map typeId).getD ""
  -- `super` in the contract with the id 9 has the type `t_type$_t_super$_C_$9_$`
  let caller? := if object.startsWith "t_type$_t_super$" then
      (object.splitOn "_$").reverse.findSome? (·.toNat?)
    else none
  let after := match caller? with
    | some c => (d.dropWhile (·.1 != c)).drop 1
    | none => d
  let named := str? j "nodeType" == some "MemberAccess" || ((str? j "name").getD "").contains '.'
  if named && caller?.isNone then id
  else
    match (d.flatMap (·.2)).find? (nat? · "id" == some id) with
    | some n => overriding after n id
    | none => id

/-- The ids of what `j` refers to, as it runs in a contract with the dispatch `d`. An operator defined
    by the user has its `function`. -/
partial def references (d : Dispatch) (j : Json) : List Nat :=
  ((nat? j "referencedDeclaration").map (d.resolve j)).toList ++ (nat? j "function").toList ++
    (children j).flatMap (references d)

/-- Whether a member of a contract is a `constant`. -/
def isConstant (n : Json) : Bool :=
  str? n "nodeType" == some "VariableDeclaration" && str? n "mutability" == some "constant"

/-- The functions, modifiers and constants that the code of a contract with the lineage `chain` may
    use, by id: those of the contract and of those it inherits from, of libraries, and outside
    contracts. The contract's other variables are not here: their initial values run in the creation code, whoever refers to them. -/
def definitions (out : Json) (chain : List Json) : List (Nat × Json) :=
  let sources := match out.getObjVal? "sources" with
    | .ok (.obj members) => members.toList
    | _ => []
  let code := ["FunctionDefinition", "ModifierDefinition"]
  let all := sources.flatMap fun (_, j) =>
    let nodes := ((j.getObjVal? "ast").toOption.map (arr · "nodes")).getD []
    nodes.flatMap fun n =>
      let of (types : List String) :=
        (arr n "nodes").filter fun m => types.contains ((str? m "nodeType").getD "")
      if code.contains ((str? n "nodeType").getD "") then [n]
      else if str? n "nodeType" == some "VariableDeclaration" then [n]
      else if str? n "nodeType" != some "ContractDefinition" then []
      else if str? n "contractKind" == some "library" then of ("VariableDeclaration" :: code)
      else if chain.any fun c => nat? c "id" == nat? n "id" then
        of code ++ (arr n "nodes").filter isConstant
      else []
  all.filterMap fun n => (nat? n "id").map (·, n)

/-- Whether the creation code runs a member of the contract without a reference to it: the
    constructor, and the initial value of a state variable. The value of a constant runs where the
    constant is used. -/
def startsCreation (n : Json) : Bool :=
  (str? n "nodeType" == some "VariableDeclaration" && !isConstant n) || str? n "kind" == some "constructor"

/-- Whether the runtime code runs a member of the contract without a reference to it: a function that
    is not internal and not the constructor, or a public constant, whose getter runs its value. -/
def startsRuntime (n : Json) : Bool :=
  (str? n "nodeType" == some "FunctionDefinition" && str? n "kind" != some "constructor" &&
    !["internal", "private"].contains ((str? n "visibility").getD "")) ||
    (isConstant n && str? n "visibility" == some "public")

/-- The constructs in what runs from the members `roots` of a contract with the dispatch `d`, each with
    its node. -/
def reachedFrom (d : Dispatch) (defs : List (Nat × Json)) (roots : List Json) :
    List (Json × String × List String) :=
  let known (ids : List Nat) := ids.filter fun i => defs.any (·.1 == i)
  let next (id : Nat) := known (((defs.lookup id).map (references d)).getD [])
  let own := roots.filterMap (nat? · "id")
  let called := (reachable next (known (roots.flatMap (references d)))).filter (!own.contains ·)
  let nodes := roots ++ called.filterMap fun i => defs.lookup i
  let recursive := nodes.filter fun n => (nat? n "id").any fun i => onCycle next i
  (recursive.map fun n => (n, s!"the recursive function `{(str? n "name").getD ""}`", [recursion])) ++
    nodes.flatMap inNode

end Constructs

open Constructs in
/-- The constructs in the code of contract `name` of `source` that can run, each once for every
    place, in the order of the source files and of the text. -/
def constructs (out : Json) (source name : String) (sources : Sources := []) : List Construct :=
  let chain := (lineage out source name).toOption.getD []
  let d := dispatch chain
  -- the constructors and variables of every base contract, and its functions unless overridden
  let members := chain.flatMap fun c => (arr c "nodes").filter fun n =>
    str? n "kind" == some "constructor" || (nat? n "id").all fun i => overriding d n i == i
  let defs := definitions out chain
  -- `contract C is B(f())`: the creation code computes the arguments of `B`'s constructor
  let baseArguments := chain.flatMap fun c => (arr c "baseContracts").flatMap (arr · "arguments")
  let part (roots : List Json) (creation : Bool) : List ((Nat × Nat) × Construct) :=
    (reachedFrom d defs roots).map fun (j, name, yul) =>
      let position := ((sources.locate j).map fun l => (l.file.id, l.offset)).getD (0, 0)
      let construct : Construct := ⟨⟨name, sources.at j⟩, yul, creation, !creation⟩
      (position, construct)
  let before (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)
  let sorted := (part (members.filter startsCreation ++ baseArguments) true ++
    part (members.filter startsRuntime) false).mergeSort fun a b => before a.1 b.1
  sorted.foldl (init := []) fun acc (_, c) =>
    if acc.any (·.found == c.found) then
      acc.map fun d => if d.found == c.found then
        { d with creation := d.creation || c.creation, runtime := d.runtime || c.runtime } else d
    else acc ++ [c]

end Ratsol.Solc
