import Ratsol.Yul.Cst

/-!
# Printing the syntax tree as Yul text

`printBlock` and `printObject` print a tree of `Ratsol.Yul.Cst` as Yul, one statement per line,
indented by four spaces per level, close to the layout `solc` uses. Literals are printed as they
were written, so parsing a text and printing the result gives the same text up to whitespace and
comments (`Ratsol.Yul.RoundTrip` checks this for every text it accepts).
-/

namespace Ratsol.Yul.Print

open Ratsol.Yul.Cst

/-! The printer builds a list of pieces of text, joined at the end: the Lean kernel, which runs
the round-trip check, appends lists in linear time but builds a long `String` from many appends in
quadratic time. -/

/-- Pieces of text, to be joined. -/
abbrev Doc := List String

def literal : Literal → Doc
  | .number t => [t]
  | .string t => ["\"", t, "\""]
  | .hex t => ["hex\"", t, "\""]
  | .bool true => ["true"]
  | .bool false => ["false"]

/-- `a, b, c`. -/
def names : List String → Doc
  | [] => []
  | [x] => [x]
  | x :: xs => x :: ", " :: names xs

mutual
def expr : Expr → Doc
  | .lit l => literal l
  | .var n => [n]
  | .call f args => f :: "(" :: exprs args ++ [")"]

/-- `e1, e2, e3`. -/
def exprs : List Expr → Doc
  | [] => []
  | [e] => expr e
  | e :: es => expr e ++ ", " :: exprs es
end

/-- Four spaces per level. -/
def indent : Nat → Doc
  | 0 => []
  | n + 1 => "    " :: indent n

/-- A block at level `n` whose statements, printed one per line at level `n + 1`, are `body`. -/
def braces (n : Nat) (empty : Bool) (body : Doc) : Doc :=
  if empty then ["{ }"] else "{\n" :: body ++ indent n ++ ["}"]

mutual
/-- A statement at level `n`, without the indentation of its first line. -/
def stmt (n : Nat) : Stmt → Doc
  | .block b => braces n b.isEmpty (lines (n + 1) b)
  | .funDef f ps rs b =>
    "function " :: f :: "(" :: names ps ++ ")" :: (if rs.isEmpty then [] else " -> " :: names rs) ++
      " " :: braces n b.isEmpty (lines (n + 1) b)
  | .letDecl xs none => "let " :: names xs
  | .letDecl xs (some e) => "let " :: names xs ++ " := " :: expr e
  | .assign xs e => names xs ++ " := " :: expr e
  | .ifStmt c b => "if " :: expr c ++ " " :: braces n b.isEmpty (lines (n + 1) b)
  | .switchStmt e cs d => "switch " :: expr e ++ cases n cs ++ dflt n d
  | .forLoop i c p b =>
    "for " :: braces n i.isEmpty (lines (n + 1) i) ++ " " :: expr c ++ " " ::
      braces n p.isEmpty (lines (n + 1) p) ++ " " :: braces n b.isEmpty (lines (n + 1) b)
  | .breakStmt => ["break"]
  | .continueStmt => ["continue"]
  | .leaveStmt => ["leave"]
  | .exprStmt e => expr e

/-- Statements at level `n`, one per line. -/
def lines (n : Nat) : List Stmt → Doc
  | [] => []
  | s :: ss => indent n ++ stmt n s ++ "\n" :: lines n ss

/-- The cases of a `switch` at level `n`, each on its own line. -/
def cases (n : Nat) : List (Literal × List Stmt) → Doc
  | [] => []
  | (l, b) :: cs =>
    "\n" :: indent n ++ "case " :: literal l ++ " " :: braces n b.isEmpty (lines (n + 1) b) ++
      cases n cs

/-- The `default` of a `switch` at level `n`, if it has one. -/
def dflt (n : Nat) : Option (List Stmt) → Doc
  | none => []
  | some b => "\n" :: indent n ++ "default " :: braces n b.isEmpty (lines (n + 1) b)
end

/-- A code block at level `n`. -/
def block (n : Nat) (b : List Stmt) : Doc := braces n b.isEmpty (lines (n + 1) b)

def data (d : Data) : Doc := "data \"" :: d.name :: "\" " :: literal d.value

mutual
/-- An object at level `n`. -/
def object (n : Nat) : Object → Doc
  | .mk name c items =>
    "object \"" :: name :: "\" {\n" :: indent (n + 1) ++ "code " :: block (n + 1) c ++ "\n" ::
      objectItems (n + 1) items ++ indent n ++ ["}"]

/-- Nested objects and data at level `n`, one per line. -/
def objectItems (n : Nat) : List (Object ⊕ Data) → Doc
  | [] => []
  | .inl o :: items => indent n ++ object n o ++ "\n" :: objectItems n items
  | .inr d :: items => indent n ++ data d ++ "\n" :: objectItems n items
end

def blockDoc (b : List Stmt) : Doc := block 0 b ++ ["\n"]

def objectDoc (o : Object) : Doc := object 0 o ++ ["\n"]

def printBlock (b : List Stmt) : String := String.join (blockDoc b)

def printObject (o : Object) : String := String.join (objectDoc o)

end Ratsol.Yul.Print
