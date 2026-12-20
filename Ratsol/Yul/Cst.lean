/-!
# Yul as written: the concrete syntax tree

The parser (`Ratsol.Yul.Parser`) turns the Yul text that `solc` prints into this tree, and the
printer (`Ratsol.Yul.Print`) turns it back into text. The tree keeps every distinction the text
makes, so that printing it again gives the same text up to whitespace and comments: a declaration
(`let x := e`) and an assignment (`x := e`) are different statements, a literal keeps its spelling
(`0x20` and `32` differ), a `switch` without `default` differs from one with an empty `default`, and
function definitions stay where they were written.

EVMYulLean's AST (`EvmYul.Yul.Ast`) drops these distinctions. `Ratsol.Yul.Lower` maps this tree to
that AST.

The grammar follows the Yul documentation (https://docs.soliditylang.org/en/latest/yul.html),
without types on identifiers (`solc`'s EVM dialect has none), plus the object notation that wraps
`solc`'s output (`object`, `code`, `data`).
-/

namespace Ratsol.Yul.Cst

/-- A literal, spelled as in the source. -/
inductive Literal where
  /-- A decimal (`32`) or hexadecimal (`0x20`) number, as written. -/
  | number (text : String)
  /-- A string literal: the bytes between the quotes, escape sequences not decoded. -/
  | string (text : String)
  /-- A hex string literal `hex"..."`: the hex digits between the quotes. -/
  | hex (text : String)
  /-- `true` or `false`. -/
  | bool (value : Bool)
  deriving Repr, DecidableEq, Inhabited

inductive Expr where
  | lit (l : Literal)
  | var (name : String)
  /-- A call of a builtin or of a function defined in the code. -/
  | call (fn : String) (args : List Expr)
  deriving Repr, Inhabited

inductive Stmt where
  | block (body : List Stmt)
  /-- `function name(params) -> rets { body }`. -/
  | funDef (name : String) (params rets : List String) (body : List Stmt)
  /-- `let x, y := e` or `let x, y` (no value). -/
  | letDecl (names : List String) (value : Option Expr)
  /-- `x, y := e`. -/
  | assign (names : List String) (value : Expr)
  | ifStmt (cond : Expr) (body : List Stmt)
  /-- `switch e case l { ... } ... default { ... }`; `dflt` is `none` when there is no `default`. -/
  | switchStmt (scrutinee : Expr) (cases : List (Literal × List Stmt)) (dflt : Option (List Stmt))
  /-- `for { init } cond { post } { body }`. -/
  | forLoop (init : List Stmt) (cond : Expr) (post body : List Stmt)
  | breakStmt
  | continueStmt
  | leaveStmt
  /-- An expression used as a statement: a call. -/
  | exprStmt (e : Expr)
  deriving Repr, Inhabited

/-- `data "name" hex"..."` or `data "name" "..."` inside an object. -/
structure Data where
  name : String
  value : Literal
  deriving Repr, DecidableEq, Inhabited

/-- `object "name" { code { ... } ... }`: the code block, then nested objects and data, in order. -/
inductive Object where
  | mk (name : String) (code : List Stmt) (items : List (Object ⊕ Data))
  deriving Repr, Inhabited

namespace Object

def name : Object → String
  | mk n _ _ => n

def code : Object → List Stmt
  | mk _ c _ => c

def items : Object → List (Object ⊕ Data)
  | mk _ _ i => i

/-- The objects nested directly in this one, in order. -/
def children (o : Object) : List Object :=
  o.items.filterMap fun | .inl c => some c | .inr _ => none

end Object

end Ratsol.Yul.Cst
