import Ratsol.Spec.Syntax
import Ratsol.Spec.Lexer

/-!
# Specification parser

`parse` turns the text of a `.spec` file into the tree of `Ratsol.Spec.Syntax`, or fails with a line
and column. There is no partial result.

```
file      := 'spec' NAME '{' (function | unselected | ghost | invariant)* '}'
function  := 'function' NAME '(' (value NAME (',' value NAME)*)? ')' ('returns' '(' returns ')')?
             '{' clause* '}'
unselected := ('receive' | 'fallback') '(' ')' '{' clause* '}'
returns   := value NAME? (',' value NAME?)*
ghost     := 'ghost' type NAME '=' NUMBER ';'
invariant := 'invariant' expr ';'
clause    := ('requires' | 'reverts_if' | 'ensures') expr ';' | 'update' NAME '=' expr ';'
           | 'emits' NAME '(' (expr (',' expr)*)? ')' ('if' expr)? ';'
type      := 'uint8' | ... | 'uint256' | 'uint' | 'int8' | ... | 'int256' | 'int'
           | 'bytes1' | ... | 'bytes32' | 'address' | 'bool'
value     := type | path
path      := NAME ('.' NAME)*
```

A `value` that is not a `type` is the name of a struct.

Expressions, from the loosest to the tightest binding operator:

| Operators | Associativity |
|---|---|
| `==>` | right |
| `c ? a : b` | right |
| `\|\|` | left |
| `&&` | left |
| `==`, `!=` | left |
| `<`, `<=`, `>`, `>=` | left |
| `+`, `-` | left |
| `*`, `/`, `%` | left |
| `**` | right |
| `!`, `-` (prefix), `m[k]`, `e.path` (postfix) | |

The primary expressions are numbers, `true`, `false`, `msg.sender`, `msg.value`, `address(this)`,
`address(0)`, `result`, `old(e)`, `type(T).max`, `type(T).min`, `sum(m)` for a path `m`, paths, `(e)` and
`forall (T x) e`, whose body extends as far to the right as possible. `sum`, `ghost`, `invariant`, `update`, `emits`, `if`,
`receive` and `fallback` are not keywords: `sum` followed by `(` is a sum, and the others only start a
declaration, a block or a clause. As in Solidity, `?:` binds looser than `||`, and comparisons looser
than arithmetic.

The parser is defined by structural recursion on a fuel that the number of tokens bounds, so the
Lean kernel can run it on a concrete text.
-/

namespace Ratsol.Spec.Parser

open Ratsol.Abi Ratsol.Spec.Syntax Ratsol.Spec.Lexer
open Ratsol.Yul.Lexer (Error)

/-- Words that cannot be used as names of parameters, `forall` variables or contracts. A function's
name may be one of them. -/
def keywords : List String :=
  ["spec", "function", "returns", "requires", "reverts_if", "ensures", "forall", "old", "type", "msg",
    "result", "true", "false"]

/-- A parser: from the remaining tokens to a result and the tokens after it. -/
abbrev P (α : Type) := List Tok → Except Error (α × List Tok)

def describe : Token → String
  | .ident n => s!"'{n}'"
  | .number n => s!"'{n}'"
  | .sym s => s!"'{s}'"

/-- The binary operators, with their precedence: a larger number binds tighter. `?:` is 2. -/
def binOp? : Token → Option (BinOp × Nat)
  | .sym "==>" => some (.imp, 1)
  | .sym "||" => some (.or, 3)
  | .sym "&&" => some (.and, 4)
  | .sym "==" => some (.eq, 5)
  | .sym "!=" => some (.ne, 5)
  | .sym "<" => some (.lt, 6)
  | .sym "<=" => some (.le, 6)
  | .sym ">" => some (.gt, 6)
  | .sym ">=" => some (.ge, 6)
  | .sym "+" => some (.add, 7)
  | .sym "-" => some (.sub, 7)
  | .sym "*" => some (.mul, 8)
  | .sym "/" => some (.div, 8)
  | .sym "%" => some (.mod, 8)
  | .sym "**" => some (.pow, 9)
  | _ => none

def clauseKind? : String → Option ClauseKind
  | "requires" => some .requires
  | "reverts_if" => some .revertsIf
  | "ensures" => some .ensures
  | _ => none

section
-- `eof`: the byte offset of the end of the input, for errors there.
variable (eof : Nat)

def fail {α : Type} (what : String) : P α
  | [] => .error ⟨eof, s!"expected {what}, found the end of the input"⟩
  | t :: _ => .error ⟨t.pos, s!"expected {what}, found {describe t.token}"⟩

/-- Consumes the symbol `s`. -/
def symbol (s : String) : P Unit
  | t :: ts => if t.token = .sym s then .ok ((), ts) else fail eof s!"'{s}'" (t :: ts)
  | [] => fail eof s!"'{s}'" []

/-- Consumes the word `k`. -/
def keyword (k : String) : P Unit
  | t :: ts => if t.token = .ident k then .ok ((), ts) else fail eof s!"'{k}'" (t :: ts)
  | [] => fail eof s!"'{k}'" []

/-- A name that is not a keyword. -/
def ident : P String
  | ⟨.ident n, p⟩ :: ts =>
    if n ∈ keywords then .error ⟨p, s!"expected a name, found the keyword '{n}'"⟩
    else .ok (n, ts)
  | ts => fail eof "a name" ts

/-- Any name, keywords included: a function's name is only looked up among the contract's functions,
so a contract whose getter is called `result`, for example, can still be specified. -/
def anyName : P String
  | ⟨.ident n, _⟩ :: ts => .ok (n, ts)
  | ts => fail eof "a name" ts

/-- A type: `uintN` (`uint` is `uint256`), `intN` (`int` is `int256`), `bytesN`, `address` or `bool`. -/
def typeName : P SolType
  | ⟨.ident "uint", _⟩ :: ts => .ok (.uint 256, ts)
  | ⟨.ident "int", _⟩ :: ts => .ok (.int 256, ts)
  | ⟨.ident n, p⟩ :: ts =>
    match SolType.ofElementaryName? n with
    | some t => .ok (t, ts)
    | none => .error ⟨p, s!"expected a type (uintN, intN, bytesN, address or bool), found '{n}'"⟩
  | ts => fail eof "a type" ts

/-- `x` followed by `.y`, zero or more times: a name, or the path to a member. The name of a member may
be a keyword. -/
def path (x : String) : P String
  | ⟨.sym ".", _⟩ :: ⟨.ident y, _⟩ :: ts => path (x ++ "." ++ y) ts
  | ⟨.sym ".", _⟩ :: ts => fail eof "the name of a member" ts
  | ts => .ok (x, ts)

/-- Is `n` spelled like an elementary type, or like a type that is not a struct? Then it is not the name
of one: `uint7`, `string`. -/
def looksElementary (n : String) : Bool :=
  let letters := n.toList.takeWhile (!·.isDigit)
  ["uint", "int", "bytes", "byte", "string", "fixed", "ufixed", "mapping", "address", "bool"].any
    (·.toList == letters)

/-- The type of a parameter or of a return value: `typeName`, or the name of a struct as written. -/
def valueType : P SolType
  | ⟨.ident n, p⟩ :: ts =>
    if looksElementary n || n ∈ keywords then typeName eof (⟨.ident n, p⟩ :: ts)
    else do
      let (s, ts) ← path eof n ts
      return (.struct s, ts)
  | ts => typeName eof ts

mutual
/-- An expression. -/
def expr : Nat → P Expr
  | 0, ts => fail eof "a less deeply nested expression" ts
  | fuel + 1, ts => do
    let (lhs, ts) ← unary fuel ts
    climb fuel 0 lhs ts

/-- After `lhs`: the binary operators and `?:` of precedence at least `minPrec`, and their right-hand
    sides. -/
def climb : Nat → Nat → Expr → P Expr
  | 0, _, _, ts => fail eof "a shorter expression" ts
  | fuel + 1, minPrec, lhs, ts =>
    match ts with
    | ⟨.sym "?", _⟩ :: ts' =>
      if minPrec ≤ 2 then do
        let (a, ts) ← expr fuel ts'
        let ((), ts) ← symbol eof ":" ts
        let (b, ts) ← unary fuel ts
        let (b, ts) ← climb fuel 2 b ts
        climb fuel minPrec (.cond lhs a b) ts
      else .ok (lhs, ts)
    | t :: ts' =>
      match binOp? t.token with
      | some (op, prec) =>
        if minPrec ≤ prec then do
          let (rhs, ts) ←
            if op = .imp then expr fuel ts'
            else do
              let (r, ts) ← unary fuel ts'
              -- `a ** b ** c` is `a ** (b ** c)`, as in Solidity
              climb fuel (if op = .pow then prec else prec + 1) r ts
          climb fuel minPrec (.bin op lhs rhs) ts
        else .ok (lhs, ts)
      | none => .ok (lhs, ts)
    | [] => .ok (lhs, [])

/-- `!e`, `-e` (which is `0 - e`), or a primary expression followed by indices and members. -/
def unary : Nat → P Expr
  | 0, ts => fail eof "a less deeply nested expression" ts
  | fuel + 1, ⟨.sym "!", _⟩ :: ts => do
    let (e, ts) ← unary fuel ts
    return (.not e, ts)
  | fuel + 1, ⟨.sym "-", _⟩ :: ts => do
    let (e, ts) ← unary fuel ts
    return (.bin .sub (.num 0) e, ts)
  | fuel + 1, ts => do
    let (e, ts) ← primary fuel ts
    indices fuel e ts

/-- `[k]` or `.x`, zero or more times, after `e`. -/
def indices : Nat → Expr → P Expr
  | 0, _, ts => fail eof "fewer indices" ts
  | fuel + 1, e, ⟨.sym "[", _⟩ :: ts => do
    let (k, ts) ← expr fuel ts
    let ((), ts) ← symbol eof "]" ts
    indices fuel (.index e k) ts
  | fuel + 1, e, ⟨.sym ".", _⟩ :: ts => do
    let (x, ts) ← match ts with
      | ⟨.ident x, _⟩ :: ts => path eof x ts
      | ts => fail eof "the name of a member" ts
    indices fuel (.member e x) ts
  | _ + 1, e, ts => .ok (e, ts)

def primary : Nat → P Expr
  | 0, ts => fail eof "a less deeply nested expression" ts
  | fuel + 1, ts =>
    match ts with
    | ⟨.number n, _⟩ :: ts => .ok (.num n, ts)
    | ⟨.ident "true", _⟩ :: ts => .ok (.bool true, ts)
    | ⟨.ident "false", _⟩ :: ts => .ok (.bool false, ts)
    | ⟨.ident "result", _⟩ :: ts => .ok (.result, ts)
    | ⟨.ident "msg", _⟩ :: ⟨.sym ".", _⟩ :: ⟨.ident "sender", _⟩ :: ts => .ok (.sender, ts)
    | ⟨.ident "msg", _⟩ :: ⟨.sym ".", _⟩ :: ⟨.ident "value", _⟩ :: ts => .ok (.value, ts)
    | ⟨.ident "msg", p⟩ :: _ => .error ⟨p, "expected msg.sender or msg.value"⟩
    | ⟨.ident "address", _⟩ :: ⟨.sym "(", _⟩ :: ⟨.ident "this", _⟩ :: ⟨.sym ")", _⟩ :: ts =>
      .ok (.self, ts)
    | ⟨.ident "address", _⟩ :: ⟨.sym "(", _⟩ :: ⟨.number 0, _⟩ :: ⟨.sym ")", _⟩ :: ts =>
      .ok (.zeroAddress, ts)
    | ⟨.ident "address", p⟩ :: ⟨.sym "(", _⟩ :: _ => .error ⟨p, "expected address(this) or address(0)"⟩
    | ⟨.ident "old", _⟩ :: ts => do
      let ((), ts) ← symbol eof "(" ts
      let (e, ts) ← expr fuel ts
      let ((), ts) ← symbol eof ")" ts
      return (.old e, ts)
    | ⟨.ident "type", _⟩ :: ts => do
      let ((), ts) ← symbol eof "(" ts
      let (t, ts) ← typeName eof ts
      let ((), ts) ← symbol eof ")" ts
      let ((), ts) ← symbol eof "." ts
      match ts with
      | ⟨.ident "max", _⟩ :: ts => return (.max t, ts)
      | ⟨.ident "min", _⟩ :: ts => return (.min t, ts)
      | ts => fail eof "'max' or 'min'" ts
    | ⟨.ident "forall", _⟩ :: ts => do
      let ((), ts) ← symbol eof "(" ts
      let (t, ts) ← typeName eof ts
      let (x, ts) ← ident eof ts
      let ((), ts) ← symbol eof ")" ts
      let (body, ts) ← expr fuel ts
      return (.all t x body, ts)
    | ⟨.sym "(", _⟩ :: ts => do
      let (e, ts) ← expr fuel ts
      let ((), ts) ← symbol eof ")" ts
      return (e, ts)
    | ⟨.ident "sum", _⟩ :: ⟨.sym "(", _⟩ :: ts => do
      let (m, ts) ← ident eof ts
      let (m, ts) ← path eof m ts
      let ((), ts) ← symbol eof ")" ts
      return (.sum m, ts)
    | ⟨.ident n, p⟩ :: ts =>
      if n ∈ keywords then .error ⟨p, s!"expected an expression, found the keyword '{n}'"⟩
      else do
        let (x, ts) ← path eof n ts
        return (.name x, ts)
    | ts => fail eof "an expression" ts
end

/-- `e, ...` up to (not including) `)`: the arguments of an event, at least one. -/
def arguments : Nat → P (List Expr)
  | 0, ts => fail eof "fewer arguments" ts
  | fuel + 1, ts => do
    let (e, ts) ← expr eof fuel ts
    match ts with
    | ⟨.sym ",", _⟩ :: ts => do
      let (es, ts) ← arguments fuel ts
      return (e :: es, ts)
    | _ => return ([e], ts)

/-- `requires e;`, `reverts_if e;`, `ensures e;`, `update x = e;` or `emits E(e, ...) if e;`, zero or
    more times. -/
def clauses : Nat → P (List Clause)
  | 0, ts => fail eof "fewer clauses" ts
  | fuel + 1, ts =>
    match ts with
    | ⟨.ident "update", p⟩ :: ts => do
      let (x, ts) ← ident eof ts
      let ((), ts) ← symbol eof "=" ts
      let (e, ts) ← expr eof fuel ts
      let ((), ts) ← symbol eof ";" ts
      let (cs, ts) ← clauses fuel ts
      return (⟨.update x, e, p⟩ :: cs, ts)
    | ⟨.ident "emits", p⟩ :: ts => do
      let (event, ts) ← anyName eof ts
      let ((), ts) ← symbol eof "(" ts
      let (args, ts) ← match ts with
        | ⟨.sym ")", _⟩ :: _ => pure ([], ts)
        | _ => arguments eof fuel ts
      let ((), ts) ← symbol eof ")" ts
      let (c, ts) ← match ts with
        | ⟨.ident "if", _⟩ :: ts => expr eof fuel ts
        | _ => pure (.bool true, ts)
      let ((), ts) ← symbol eof ";" ts
      let (cs, ts) ← clauses fuel ts
      return (⟨.emits event args, c, p⟩ :: cs, ts)
    | ⟨.ident k, p⟩ :: ts' =>
      match clauseKind? k with
      | some kind => do
        let (e, ts) ← expr eof fuel ts'
        let ((), ts) ← symbol eof ";" ts
        let (cs, ts) ← clauses fuel ts
        return (⟨kind, e, p⟩ :: cs, ts)
      | none => .ok ([], ts)
    | _ => .ok ([], ts)

/-- `T x, ...` up to (not including) `)`. -/
def params : Nat → P (List Param)
  | 0, ts => fail eof "fewer parameters" ts
  | fuel + 1, ts => do
    let (t, ts) ← valueType eof ts
    let (x, ts) ← ident eof ts
    match ts with
    | ⟨.sym ",", _⟩ :: ts => do
      let (ps, ts) ← params fuel ts
      return (⟨t, x⟩ :: ps, ts)
    | _ => return ([⟨t, x⟩], ts)

/-- `T, ...` or `T x, ...` up to (not including) `)`: the types of the return values, with their names or
    `""`. -/
def returnValues : Nat → P (List Param)
  | 0, ts => fail eof "fewer return values" ts
  | fuel + 1, ts => do
    let (t, ts) ← valueType eof ts
    let (x, ts) ← match ts with
      | ⟨.ident _, _⟩ :: _ => ident eof ts
      | _ => pure ("", ts)
    match ts with
    | ⟨.sym ",", _⟩ :: ts => do
      let (ps, ts) ← returnValues fuel ts
      return (⟨t, x⟩ :: ps, ts)
    | _ => return ([⟨t, x⟩], ts)

/-- The functions, ghost variables and invariants of a file, each in the order written. -/
structure Items where
  functions : List Function := []
  ghosts : List Ghost := []
  invariants : List Clause := []

/-- `() { clauses }`, after `receive` or `fallback`. -/
def unselectedBlock (fuel : Nat) : P (List Clause) := fun ts => do
  let ((), ts) ← symbol eof "(" ts
  let ((), ts) ← symbol eof ")" ts
  let ((), ts) ← symbol eof "{" ts
  let (cs, ts) ← clauses eof fuel ts
  let ((), ts) ← symbol eof "}" ts
  return (cs, ts)

/-- `function f(...) returns (...) { clauses }`, `receive() { clauses }`, `fallback() { clauses }`,
    `ghost T x = n;` or `invariant e;`, zero or more times, in any order. -/
def items : Nat → P Items
  | 0, ts => fail eof "fewer functions" ts
  | fuel + 1, ts =>
    match ts with
    | ⟨.ident "function", p⟩ :: ts => do
      let (name, ts) ← anyName eof ts
      let ((), ts) ← symbol eof "(" ts
      let (ps, ts) ← match ts with
        | ⟨.sym ")", _⟩ :: _ => pure ([], ts)
        | _ => params eof fuel ts
      let ((), ts) ← symbol eof ")" ts
      let (ret, ts) ← match ts with
        | ⟨.ident "returns", _⟩ :: ts => do
          let ((), ts) ← symbol eof "(" ts
          let (rs, ts) ← returnValues eof fuel ts
          let ((), ts) ← symbol eof ")" ts
          pure (rs, ts)
        | _ => pure ([], ts)
      let ((), ts) ← symbol eof "{" ts
      let (cs, ts) ← clauses eof fuel ts
      let ((), ts) ← symbol eof "}" ts
      let (r, ts) ← items fuel ts
      return ({ r with functions := ⟨none, name, ps, ret, cs, p⟩ :: r.functions }, ts)
    | ⟨.ident "receive", p⟩ :: ts => do
      let (cs, ts) ← unselectedBlock eof fuel ts
      let (r, ts) ← items fuel ts
      return ({ r with functions := ⟨some .receive, "receive", [], [], cs, p⟩ :: r.functions }, ts)
    | ⟨.ident "fallback", p⟩ :: ts => do
      let (cs, ts) ← unselectedBlock eof fuel ts
      let (r, ts) ← items fuel ts
      return ({ r with functions := ⟨some .fallback, "fallback", [], [], cs, p⟩ :: r.functions }, ts)
    | ⟨.ident "ghost", p⟩ :: ts => do
      let (t, ts) ← typeName eof ts
      let (x, ts) ← ident eof ts
      let ((), ts) ← symbol eof "=" ts
      let (init, ts) ← match ts with
        | ⟨.number n, _⟩ :: ts => pure (n, ts)
        | ts => fail eof "a number" ts
      let ((), ts) ← symbol eof ";" ts
      let (r, ts) ← items fuel ts
      return ({ r with ghosts := ⟨t, x, init, p⟩ :: r.ghosts }, ts)
    | ⟨.ident "invariant", p⟩ :: ts => do
      let (e, ts) ← expr eof fuel ts
      let ((), ts) ← symbol eof ";" ts
      let (r, ts) ← items fuel ts
      return ({ r with invariants := ⟨.invariant, e, p⟩ :: r.invariants }, ts)
    | _ => .ok ({}, ts)

/-- A whole file: `spec C { items }` and nothing after it. -/
def file (ts : List Tok) : Except Error SpecFile := do
  let fuel := 8 * ts.length + 8
  let ((), ts) ← keyword eof "spec" ts
  let pos := match ts with
    | t :: _ => t.pos
    | [] => eof
  let (name, ts) ← ident eof ts
  let ((), ts) ← symbol eof "{" ts
  let (r, ts) ← items eof fuel ts
  let ((), ts) ← symbol eof "}" ts
  match ts with
  | [] => .ok ⟨name, pos, r.functions, r.ghosts, r.invariants⟩
  | t :: _ => .error ⟨t.pos, s!"expected the end of the input, found {describe t.token}"⟩

end

/-- The specification written in `text`, or an error with a line and column. -/
def parse (text : String) : Except String SpecFile :=
  match lex text with
  | .error e => .error (e.render text)
  | .ok ts =>
    match file text.toByteArray.size ts with
    | .ok s => .ok s
    | .error e => .error (e.render text)

end Ratsol.Spec.Parser
