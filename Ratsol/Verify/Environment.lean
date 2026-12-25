import Ratsol.Yul.Lower

/-!
# Builtins whose value or effect the model does not have

The calls and deployments that theorems and replays are about (`Ratsol.Yul.txStateWith`,
`Ratsol.Yul.deployStateWith`) run in a state that holds one account, at a fixed address, with
balance 0, and a default block and transaction: the timestamp is 0, for example. A verdict on code
that reads any of these would be about those values only: a correct contract could be `DISPROVED`
because the replay runs before its start time, or at an address no deployment has.
Calls to other contracts, `create` and `selfdestruct` act on accounts the state does not have.

`unmodelled` finds these builtins in the runtime and the creation code, and `prepare` refuses a
contract that uses one. The parser accepts most of them: the semantics runs them, and the
differential test compares them with the EVM in the environment they are given. It does not accept
`extcodecopy`, `extcodehash`, `create` and `create2`, but `prepare` parses the creation code only as
a syntax tree, so they are here too, for constructors.

The caller, the value, the calldata and the storage are not here: the theorems hold for all of them.
-/

namespace Ratsol.Verify

open Ratsol.Yul

/-- The Yul builtins that `ratsol verify` refuses, each with what it is in Solidity, if that has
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
/-- The names called in a statement, function definitions included. -/
def stmtCalls : Cst.Stmt → List String
  | .block b | .funDef _ _ _ b => stmtsCalls b
  | .letDecl _ (some e) | .assign _ e | .exprStmt e => exprCalls e
  | .ifStmt c b => exprCalls c ++ stmtsCalls b
  | .switchStmt e cs d => exprCalls e ++ casesCalls cs ++ dfltCalls d
  | .forLoop i c p b => stmtsCalls i ++ exprCalls c ++ stmtsCalls p ++ stmtsCalls b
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

/-- The builtins of `unmodelledBuiltins` that `code` calls, each once, in the order of that list, as
    a reason names them. -/
def unmodelled (code : List Cst.Stmt) : List String :=
  let calls := stmtsCalls code
  (unmodelledBuiltins.filter fun (f, _) => calls.contains f).map fun
    | (f, some solidity) => s!"{f} ({solidity})"
    | (f, none) => f

/-- Fails if the runtime or the creation code in `solc`'s `irOptimized` output uses a builtin of
    `unmodelledBuiltins`, and names all that it uses. -/
def checkEnvironment (yul : String) : Except String Unit := do
  let creation ← readObject yul
  let runtime ← creation.deployed
  let parts := [("runtime", unmodelled runtime.code), ("creation", unmodelled creation.code)]
  let uses := parts.filterMap fun (part, names) =>
    if names.isEmpty then none else some s!"the {part} code uses {", ".intercalate names}"
  unless uses.isEmpty do .error ("; ".intercalate uses)

end Ratsol.Verify
