import Ratsol.Yul.Lower

/-!
# Defining a contract from `solc`'s output

`yul_runtime% text` runs `readRuntimeCode` on `text` while the definition is elaborated and
produces the contract as a term (`yul_creation% text` does the same with `readCreationCode`, for
the creation code), written the way EVMYulLean's Yul notation (`<s ... >`) writes it,
so that proofs about it see the same term as before.

The elaborator is not trusted. A contract defined with it comes with a theorem, checked by the
kernel, that the parser reads the text as that contract:

```
def ownerYul : String := include_str "Owner.yul"
def ownerCode : YulContract := yul_runtime% ownerYul
theorem ownerCode_read : readRuntime ownerYul = .ok ownerCode := by kernel_rfl
```
-/

namespace Ratsol.Yul.Elab

open Lean Elab Term Meta
open EvmYul.Yul.Ast EvmYul.Yul.Notation

def strLit (s : String) : Term := Syntax.mkStrLit s

def strList (xs : List String) : TermElabM Term := do
  let xs := xs.toArray.map strLit
  `([$xs,*])

/-- A literal word, as `<s ... >` writes it: `.ofNat n`. -/
def literalTerm (v : EvmYul.Yul.Ast.Literal) : TermElabM Term := `(.ofNat $(quote v.toNat))

mutual
partial def exprTerm : EvmYul.Yul.Ast.Expr → TermElabM Term
  | .Lit v => do `(EvmYul.Yul.Ast.Expr.Lit $(← literalTerm v))
  | .Var x => `(EvmYul.Yul.Ast.Expr.Var $(strLit x))
  | .Call (.inl p) args => do
    let args ← args.toArray.mapM exprTerm
    `(EvmYul.Yul.Ast.Expr.Call (Sum.inl $(← translatePrimOp p)) [$args,*])
  | .Call (.inr f) args => do
    let args ← args.toArray.mapM exprTerm
    `(EvmYul.Yul.Ast.Expr.Call (Sum.inr $(strLit f)) [$args,*])
end

mutual
partial def stmtsTerm (ss : List EvmYul.Yul.Ast.Stmt) : TermElabM Term := do
  let ss ← ss.toArray.mapM stmtTerm
  `([$ss,*])

partial def stmtTerm : EvmYul.Yul.Ast.Stmt → TermElabM Term
  | .Block ss => do `(EvmYul.Yul.Ast.Stmt.Block $(← stmtsTerm ss))
  | .Let xs none => do `(EvmYul.Yul.Ast.Stmt.Let $(← strList xs) .none)
  | .Let xs (some e) => do `(EvmYul.Yul.Ast.Stmt.Let $(← strList xs) (.some $(← exprTerm e)))
  | .ExprStmtCall e => do `(EvmYul.Yul.Ast.Stmt.ExprStmtCall $(← exprTerm e))
  | .Switch e cs d => do
    let cs ← cs.toArray.mapM fun (v, b) => do `(($(← literalTerm v), $(← stmtsTerm b)))
    `(EvmYul.Yul.Ast.Stmt.Switch $(← exprTerm e) [$cs,*] $(← stmtsTerm d))
  | .For c p b => do `(EvmYul.Yul.Ast.Stmt.For $(← exprTerm c) $(← stmtsTerm p) $(← stmtsTerm b))
  | .If c b => do `(EvmYul.Yul.Ast.Stmt.If $(← exprTerm c) $(← stmtsTerm b))
  | .Continue => `(EvmYul.Yul.Ast.Stmt.Continue)
  | .Break => `(EvmYul.Yul.Ast.Stmt.Break)
  | .Leave => `(EvmYul.Yul.Ast.Stmt.Leave)
end

/-- The function table: `∅`, then each definition inserted in order (as `Lower.functionTable`). -/
def functionsTerm (fns : Lower.Fns) : TermElabM Term := do
  let empty ← `(∅)
  fns.foldlM (init := empty) fun m (f, .Def ps rs b) => do
    let d ← `(EvmYul.Yul.Ast.FunctionDefinition.Def $(← strList ps) $(← strList rs) $(← stmtsTerm b))
    `(Finmap.insert $(strLit f) $d $m)

/-- The contract `read` gives for the text `t`, a closed `String` term, as a term; `name` is the
    elaborator's name for errors. -/
def contractTerm (name : String) (read : String → Except String (EvmYul.Yul.Ast.Stmt × Lower.Fns))
    (t : Term) : TermElabM Lean.Expr := do
  let text ← unsafe evalTerm String (mkConst ``String) t
  match read text with
  | .error e => throwError "{name}: {e}"
  | .ok (dispatcher, fns) =>
    let stx ← `({ dispatcher := $(← stmtTerm dispatcher), functions := $(← functionsTerm fns) })
    elabTerm stx (some (mkConst ``EvmYul.Yul.Ast.YulContract))

/-- `yul_runtime% text`: the runtime contract that `readRuntime text` gives, computed while
    elaborating. `text` must be a closed `String` term. -/
elab "yul_runtime% " t:term : term => contractTerm "yul_runtime%" readRuntimeCode t

/-- `yul_creation% text`: the creation code that `readCreation text` gives, computed while
    elaborating. `text` must be a closed `String` term. -/
elab "yul_creation% " t:term : term => contractTerm "yul_creation%" readCreationCode t

end Ratsol.Yul.Elab
