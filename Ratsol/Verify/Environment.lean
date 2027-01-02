import Ratsol.Solc.Constructs
import Ratsol.Yul.Lower

/-!
# Yul that `ratsol verify` refuses

The calls and deployments that theorems and replays are about (`Ratsol.Yul.txStateWith`,
`Ratsol.Yul.deployStateWith`) run in a state that holds one account, with
balance 0, and a default block and transaction: the timestamp is 0, for example. A verdict on code
that reads any of these would be about those values only: a correct contract could be `DISPROVED`
because the replay runs before its start time.
Calls to other contracts, `create` and `selfdestruct` act on accounts the state does not have.

`returndatacopy` is here for another reason: the semantics has it, but it does not do what the EVM does.
Reading past the end of the return data fails on the EVM, and gives zeros in the semantics. Without calls to
other contracts the return data is always empty, so on chain every `returndatacopy` fails, except one of no
bytes from position 0. A contract that always reverts could be `DISPROVED`. `solc` itself writes this builtin
only after a call to another account, which is refused anyway. It can go from the list once the
semantics fails there as well.

`checkCode` finds these builtins in the runtime and the creation code, and `prepare` refuses a
contract that uses one. The parser accepts most of them: the semantics runs them, and the
differential test compares them with the EVM in the environment they are given. It does not accept
`extcodecopy`, `extcodehash`, `create` and `create2`, but `prepare` parses the creation code only as
a syntax tree, so they are here too, for constructors.

Loops and recursion are refused as well. The semantics runs them, but the proofs do not go through
them, so the result would be `UNKNOWN` without saying what stands in the way. Both the Yul and the
source must have them: a library's function with a loop does not matter to a contract that does not
call it, and a loop only `solc` wrote, such as the one for `**`, may be on a path the proof does not
need. In creation code they matter only if there is a theorem about the deployment, for a
specification with an invariant.

The caller, the value, the calldata, the storage, the contract's address and its immutables are not
here: the theorems hold for all of them (`Ratsol.Verify.prepare` makes them about any address when the
code reads it).
-/

namespace Ratsol.Verify

open Ratsol.Solc Ratsol.Yul

/-- The Yul builtins the model has no value or effect for, or another effect than the EVM, each with what it
    is in Solidity, if that has another name. -/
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
  ("balance", "<address>.balance"),
  ("selfbalance", "address(this).balance"), ("extcodesize", "<address>.code.length"),
  ("extcodecopy", "<address>.code"), ("extcodehash", "<address>.codehash"),
  -- calls to other contracts, new contracts, and the end of this one
  ("call", none), ("callcode", none), ("staticcall", none), ("delegatecall", none),
  ("create", none), ("create2", none), ("selfdestruct", none),
  -- in the semantics, but there it does not fail past the end of the return data
  ("returndatacopy", none)]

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
  [(forLoop, forLoop), (recursion, recursion)]

/-- What `code` uses of `refused` except `allowed`, each once, in the order of that list. -/
def refusedIn (code : List Cst.Stmt) (allowed : List String := []) : List (String × String) :=
  let calls := stmtsCalls code ++ if hasRecursion code then [recursion] else []
  refused.filter fun (f, _) => calls.contains f && !allowed.contains f

/-- The builtins that Cancun added to Yul. -/
def cancunBuiltins : List String := ["blobbasefee", "blobhash", "mcopy", "tload", "tstore"]

/-- Fails if `code`, compiled for `evmVersion`, uses a builtin that this EVM version does not have: the
    semantics models Cancun, where it would do something. `solc` does not write such code, and a function
    of that name in inline assembly has another name in its output. -/
def checkEvmVersion (evmVersion : String) (code : List Cst.Stmt) : Except String Unit := do
  if evmVersion == "cancun" then return
  let calls := stmtsCalls code
  let used := cancunBuiltins.filter calls.contains
  unless used.isEmpty do
    throw s!"the code uses {", ".intercalate used}, which the EVM version {evmVersion} does not have"

/-- Fails if the runtime or the creation code uses something of `refused`. The reason names the
    constructs of the source it comes from, with their places, and then the builtins none of them
    accounts for.

    A loop or recursion is refused only if the source has it: `solc` writes loops of its own, for `**`
    and to copy arrays, and dispatches function pointers in a way that can look like recursion. In
    creation code it is refused only for `deployment`: if a theorem about the deployment is to be
    proved. Creation code may also read its own bytes. -/
def checkCode (constructs : List Construct) (creation runtime : List Cst.Stmt)
    (deployment : Bool) : Except String Unit := do
  let check (part : String) (constructs : List Construct) (code : List Cst.Stmt)
      (allowed : List String) : List Construct × Option String :=
    let used := refusedIn code allowed
    let shown := constructs.filter (·.yul.any fun y => used.any (·.1 == y))
    let left := used.filter fun (f, _) =>
      f != forLoop && f != recursion && !(shown.any (·.yul.contains f))
    (shown, if left.isEmpty then none
      else some s!"the {part} code uses {", ".intercalate (left.map (·.2))}")
  let allowed := Lower.codeBuiltins ++ if deployment then [] else [forLoop, recursion]
  let (inRuntime, runtimeLeft) := check "runtime" (constructs.filter (·.runtime)) runtime []
  let (inCreation, creationLeft) :=
    check "creation" (constructs.filter (·.creation)) creation allowed
  let shown := constructs.filter fun c =>
    (inRuntime ++ inCreation).any (·.found == c.found)
  let named := if shown.isEmpty then [] else [", ".intercalate (shown.map (·.found.render))]
  let reasons := named ++ runtimeLeft.toList ++ creationLeft.toList
  unless reasons.isEmpty do .error ("; ".intercalate reasons)

end Ratsol.Verify
