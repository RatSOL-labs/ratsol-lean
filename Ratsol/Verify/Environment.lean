import Ratsol.Solc.Constructs
import Ratsol.Yul.Lower

/-!
# Yul that `ratsol verify` refuses

The calls and deployments that theorems and replays are about (`Ratsol.Yul.txStateWith`,
`Ratsol.Yul.deployStateWith`) run in a state that holds one account, at a fixed address, with
balance 0, and a default block and transaction: the timestamp is 0, for example. A verdict on code
that reads any of these would be about those values only: a correct contract could be `DISPROVED`
because the replay runs before its start time, or at an address no deployment has.
Calls to other contracts, `create` and `selfdestruct` act on accounts the state does not have.

`checkCode` finds these builtins in the runtime and the creation code, and `prepare` refuses a
contract that uses one. The parser accepts most of them: the semantics runs them, and the
differential test compares them with the EVM in the environment they are given. It does not accept
`extcodecopy`, `extcodehash`, `create` and `create2`, but `prepare` parses the creation code only as
a syntax tree, so they are here too, for constructors.

Loops and recursion are refused as well. The semantics runs them, but the proofs do not go through
them, so the result would be `UNKNOWN` without saying what stands in the way. The Yul decides, not the
source: a library's function with a loop does not matter to a contract that does not call it. In creation code
they matter only if there is a theorem about the deployment, for a specification with an invariant.

The caller, the value, the calldata and the storage are not here: the theorems hold for all of them.
-/

namespace Ratsol.Verify

open Ratsol.Solc Ratsol.Yul

/-- The Yul builtins the model has no value or effect for, each with what it is in Solidity, if that has
    another name. -/
def unmodelledBuiltins : List (String × Option String) := [
  -- the block
  ("timestamp", "block.timestamp"), ("number", "block.number"), ("chainid", "block.chainid"),
  ("coinbase", "block.coinbase"), ("prevrandao", "block.prevrandao"),
  ("gaslimit", "block.gaslimit"), ("basefee", "block.basefee"),
  ("blobbasefee", "block.blobbasefee"), ("blockhash", none),
  -- the transaction; transient storage keeps what earlier calls of the same transaction wrote
  ("origin", "tx.origin"), ("gasprice", "tx.gasprice"), ("blobhash", none), ("gas", "gasleft()"),
  ("tload", "transient storage"),
  -- accounts
  ("address", "address(this)"), ("balance", "<address>.balance"),
  ("selfbalance", "address(this).balance"), ("extcodesize", "<address>.code.length"),
  ("extcodecopy", "<address>.code"), ("extcodehash", "<address>.codehash"),
  -- calls to other contracts, new contracts, and the end of this one
  ("call", none), ("callcode", none), ("staticcall", none), ("delegatecall", none),
  ("create", none), ("create2", none), ("selfdestruct", none)]

mutual
/-- The names called in an expression, builtins and functions, in the order written. -/
def exprCalls : Cst.Expr → List String
  | .call f args => f :: exprsCalls args
  | .lit _ | .var _ => []

def exprsCalls : List Cst.Expr → List String
  | [] => []
  | e :: es => exprCalls e ++ exprsCalls es
end

mutual
/-- The names called in a statement, function definitions included. A loop counts as a call of
    `forLoop`. -/
def stmtCalls : Cst.Stmt → List String
  | .block b | .funDef _ _ _ b => stmtsCalls b
  | .letDecl _ (some e) | .assign _ e | .exprStmt e => exprCalls e
  | .ifStmt c b => exprCalls c ++ stmtsCalls b
  | .switchStmt e cs d => exprCalls e ++ casesCalls cs ++ dfltCalls d
  | .forLoop i c p b => forLoop :: stmtsCalls i ++ exprCalls c ++ stmtsCalls p ++ stmtsCalls b
  | .letDecl _ none | .breakStmt | .continueStmt | .leaveStmt => []

def stmtsCalls : List Cst.Stmt → List String
  | [] => []
  | s :: ss => stmtCalls s ++ stmtsCalls ss

def casesCalls : List (Cst.Literal × List Cst.Stmt) → List String
  | [] => []
  | (_, b) :: cs => stmtsCalls b ++ casesCalls cs

def dfltCalls : Option (List Cst.Stmt) → List String
  | none => []
  | some b => stmtsCalls b
end

/-- Whether a function defined at the top of `code` calls itself, directly or through others. `solc`'s
    optimizer moves every function there and gives each a name of its own. -/
def hasRecursion (code : List Cst.Stmt) : Bool :=
  let functions := code.filterMap fun
    | .funDef f _ _ b => some (f, stmtsCalls b)
    | _ => none
  let next (f : String) := ((functions.lookup f).getD []).filter fun g => functions.any (·.1 == g)
  functions.any fun (f, _) => Constructs.onCycle next f

/-- What is refused, each with how a reason describes it when the source does not show it: the
    builtins of `unmodelledBuiltins`, those that only creation code can use, loops and recursion. -/
def refused : List (String × String) :=
  (unmodelledBuiltins.map fun
    | (f, some solidity) => (f, s!"{f} ({solidity})")
    | (f, none) => (f, f)) ++
  Lower.codeBuiltins.map (fun f => (f, f)) ++
  [(forLoop, "a loop, such as one that copies an array"), (recursion, recursion)]

/-- What `code` uses of `refused` except `allowed`, each once, in the order of that list. -/
def refusedIn (code : List Cst.Stmt) (allowed : List String := []) : List (String × String) :=
  let calls := stmtsCalls code ++ if hasRecursion code then [recursion] else []
  refused.filter fun (f, _) => calls.contains f && !allowed.contains f

/-- Fails if the runtime or the creation code uses something of `refused`. Creation code may read its
    own bytes, and have loops and recursion unless `deployment`: whether a theorem about the
    deployment is to be proved. The reason names the
    constructs of the source it comes from, with their places, and then what none of them accounts
    for: `solc` writes some Yul on its own. -/
def checkCode (constructs : List Construct) (creation runtime : List Cst.Stmt)
    (deployment : Bool) : Except String Unit := do
  let allowed := Lower.codeBuiltins ++ if deployment then [] else [forLoop, recursion]
  let parts := [("runtime", refusedIn runtime), ("creation", refusedIn creation allowed)]
  let used := parts.flatMap fun (_, fs) => fs.map (·.1)
  let shown := constructs.filter (·.yul.any used.contains)
  let left := parts.filterMap fun (part, fs) =>
    match fs.filter fun (f, _) => !(shown.any (·.yul.contains f)) with
    | [] => none
    | fs => some s!"the {part} code uses {", ".intercalate (fs.map (·.2))}"
  let named := if shown.isEmpty then [] else [", ".intercalate (shown.map (·.found.render))]
  unless (named ++ left).isEmpty do .error ("; ".intercalate (named ++ left))

end Ratsol.Verify
