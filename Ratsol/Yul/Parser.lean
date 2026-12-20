import Ratsol.Yul.Cst
import Ratsol.Yul.Lexer

/-!
# Yul parser

`parseBlock` and `parseObject` turn Yul text into the concrete syntax tree of `Ratsol.Yul.Cst`:
`parseBlock` a code block (`{ ... }`), `parseObject` the object notation `solc` prints
(`object "C" { code { ... } object "C_deployed" { ... } data ".metadata" hex"..." }`).

The grammar is the Yul grammar from the Solidity documentation, without types on identifiers. The
result is either the whole tree or an error with a line and column; there is no partial result.

Like the lexer, the parser is defined by structural recursion (on a fuel that the input length
bounds), so the Lean kernel can run it on a concrete text.
-/

namespace Ratsol.Yul.Parser

open Ratsol.Yul.Cst Ratsol.Yul.Lexer

/-- Words that cannot be used as identifiers. -/
def keywords : List String :=
  ["function", "let", "if", "switch", "case", "default", "for", "break", "continue", "leave",
    "true", "false"]

/-- A parser: from the remaining tokens to a result and the tokens after it. -/
abbrev P (α : Type) := List Tok → Except Error (α × List Tok)

def describe : Token → String
  | .ident n => s!"'{n}'"
  | .number t => s!"'{t}'"
  | .string _ => "a string literal"
  | .hexString _ => "a hex string literal"
  | .sym s => s!"'{s}'"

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

/-- Consumes the keyword `k`. -/
def keyword (k : String) : P Unit
  | t :: ts => if t.token = .ident k then .ok ((), ts) else fail eof s!"'{k}'" (t :: ts)
  | [] => fail eof s!"'{k}'" []

/-- An identifier that is not a keyword. -/
def ident : P String
  | ⟨.ident n, p⟩ :: ts =>
    if n ∈ keywords then .error ⟨p, s!"expected an identifier, found the keyword '{n}'"⟩
    else .ok (n, ts)
  | ts => fail eof "an identifier" ts

/-- `x, y, z` (at least one identifier). `fuel` bounds the length. -/
def identList : Nat → P (List String)
  | 0, ts => fail eof "a shorter identifier list" ts
  | fuel + 1, ts => do
    let (x, ts) ← ident eof ts
    match ts with
    | ⟨.sym ",", _⟩ :: ts => do
      let (xs, ts) ← identList fuel ts
      return (x :: xs, ts)
    | _ => return ([x], ts)

/-- A literal: a number, a string, a hex string, `true` or `false`. -/
def literal : P Literal
  | ⟨.number t, _⟩ :: ts => .ok (.number t, ts)
  | ⟨.string t, _⟩ :: ts => .ok (.string t, ts)
  | ⟨.hexString t, _⟩ :: ts => .ok (.hex t, ts)
  | ⟨.ident "true", _⟩ :: ts => .ok (.bool true, ts)
  | ⟨.ident "false", _⟩ :: ts => .ok (.bool false, ts)
  | ts => fail eof "a literal" ts

mutual
/-- An expression: a literal, a variable, or a call `f(args)`. -/
def expr : Nat → P Expr
  | 0, ts => fail eof "a less deeply nested expression" ts
  | fuel + 1, ts =>
    match ts with
    | ⟨.ident f, p⟩ :: ⟨.sym "(", _⟩ :: ts =>
      if f ∈ keywords then .error ⟨p, s!"expected a function name, found the keyword '{f}'"⟩
      else do
        let (args, ts) ← callArgs fuel ts
        return (.call f args, ts)
    | ⟨.ident n, p⟩ :: ts' =>
      if n = "true" || n = "false" then do
        let (l, ts) ← literal eof ts
        return (.lit l, ts)
      else if n ∈ keywords then .error ⟨p, s!"expected an expression, found the keyword '{n}'"⟩
      else .ok (.var n, ts')
    | _ =>
      match literal eof ts with
      | .ok (l, ts) => .ok (.lit l, ts)
      | .error _ => fail eof "an expression" ts

/-- The arguments of a call, after `(`, up to and including `)`. -/
def callArgs : Nat → P (List Expr)
  | 0, ts => fail eof "fewer arguments" ts
  | fuel + 1, ts =>
    match ts with
    | ⟨.sym ")", _⟩ :: ts => .ok ([], ts)
    | _ => moreArgs fuel ts

/-- At least one argument, then `)`. -/
def moreArgs : Nat → P (List Expr)
  | 0, ts => fail eof "fewer arguments" ts
  | fuel + 1, ts => do
    let (e, ts) ← expr fuel ts
    match ts with
    | ⟨.sym ",", _⟩ :: ts => do
      let (es, ts) ← moreArgs fuel ts
      return (e :: es, ts)
    | ⟨.sym ")", _⟩ :: ts => return ([e], ts)
    | ts => fail eof "',' or ')'" ts
end

mutual
/-- A statement. -/
def stmt : Nat → P Stmt
  | 0, ts => fail eof "a less deeply nested statement" ts
  | fuel + 1, ts =>
    match ts with
    | ⟨.sym "{", _⟩ :: _ => do
      let (b, ts) ← block fuel ts
      return (.block b, ts)
    | ⟨.ident "function", _⟩ :: ts => do
      let (name, ts) ← ident eof ts
      let ((), ts) ← symbol eof "(" ts
      let (params, ts) ← match ts with
        | ⟨.sym ")", _⟩ :: _ => pure ([], ts)
        | _ => identList eof fuel ts
      let ((), ts) ← symbol eof ")" ts
      let (rets, ts) ← match ts with
        | ⟨.sym "->", _⟩ :: ts => identList eof fuel ts
        | _ => pure ([], ts)
      let (body, ts) ← block fuel ts
      return (.funDef name params rets body, ts)
    | ⟨.ident "let", _⟩ :: ts => do
      let (names, ts) ← identList eof fuel ts
      match ts with
      | ⟨.sym ":=", _⟩ :: ts => do
        let (e, ts) ← expr eof fuel ts
        return (.letDecl names (some e), ts)
      | _ => return (.letDecl names none, ts)
    | ⟨.ident "if", _⟩ :: ts => do
      let (c, ts) ← expr eof fuel ts
      let (b, ts) ← block fuel ts
      return (.ifStmt c b, ts)
    | ⟨.ident "switch", p⟩ :: ts => do
      let (e, ts) ← expr eof fuel ts
      let (cases, ts) ← switchCases fuel ts
      let (dflt, ts) ← match ts with
        | ⟨.ident "default", _⟩ :: ts => do
          let (b, ts) ← block fuel ts
          pure (some b, ts)
        | _ => pure (none, ts)
      if cases.isEmpty && dflt.isNone then
        .error ⟨p, "a switch needs at least one case or a default"⟩
      else return (.switchStmt e cases dflt, ts)
    | ⟨.ident "for", _⟩ :: ts => do
      let (init, ts) ← block fuel ts
      let (c, ts) ← expr eof fuel ts
      let (post, ts) ← block fuel ts
      let (body, ts) ← block fuel ts
      return (.forLoop init c post body, ts)
    | ⟨.ident "break", _⟩ :: ts => .ok (.breakStmt, ts)
    | ⟨.ident "continue", _⟩ :: ts => .ok (.continueStmt, ts)
    | ⟨.ident "leave", _⟩ :: ts => .ok (.leaveStmt, ts)
    | ⟨.ident _, _⟩ :: ⟨.sym "(", _⟩ :: _ => do
      let (e, ts) ← expr eof fuel ts
      return (.exprStmt e, ts)
    | ⟨.ident _, _⟩ :: _ => do
      let (names, ts) ← identList eof fuel ts
      let ((), ts) ← symbol eof ":=" ts
      let (e, ts) ← expr eof fuel ts
      return (.assign names e, ts)
    | ts => fail eof "a statement" ts

/-- `case literal { ... }`, zero or more times. -/
def switchCases : Nat → P (List (Literal × List Stmt))
  | 0, ts => fail eof "fewer cases" ts
  | fuel + 1, ts =>
    match ts with
    | ⟨.ident "case", _⟩ :: ts => do
      let (l, ts) ← literal eof ts
      let (b, ts) ← block fuel ts
      let (cs, ts) ← switchCases fuel ts
      return ((l, b) :: cs, ts)
    | _ => .ok ([], ts)

/-- `{ statements }`. -/
def block : Nat → P (List Stmt)
  | 0, ts => fail eof "a less deeply nested block" ts
  | fuel + 1, ts => do
    let ((), ts) ← symbol eof "{" ts
    stmts fuel ts

/-- Statements up to and including the closing `}`. -/
def stmts : Nat → P (List Stmt)
  | 0, ts => fail eof "fewer statements" ts
  | fuel + 1, ts =>
    match ts with
    | ⟨.sym "}", _⟩ :: ts => .ok ([], ts)
    | _ => do
      let (s, ts) ← stmt fuel ts
      let (ss, ts) ← stmts fuel ts
      return (s :: ss, ts)
end

/-- A string literal used as a name (`object "C"`, `data ".metadata"`). -/
def name : P String
  | ⟨.string t, _⟩ :: ts => .ok (t, ts)
  | ts => fail eof "a name in quotes" ts

mutual
/-- `object "name" { code { ... } items }`. -/
def object : Nat → P Object
  | 0, ts => fail eof "a less deeply nested object" ts
  | fuel + 1, ts => do
    let ((), ts) ← keyword eof "object" ts
    let (n, ts) ← name eof ts
    let ((), ts) ← symbol eof "{" ts
    let ((), ts) ← keyword eof "code" ts
    let (c, ts) ← block eof fuel ts
    let (items, ts) ← objectItems fuel ts
    return (.mk n c items, ts)

/-- Nested objects and data, up to and including the closing `}`. -/
def objectItems : Nat → P (List (Object ⊕ Data))
  | 0, ts => fail eof "fewer objects" ts
  | fuel + 1, ts =>
    match ts with
    | ⟨.sym "}", _⟩ :: ts => .ok ([], ts)
    | ⟨.ident "object", _⟩ :: _ => do
      let (o, ts) ← object fuel ts
      let (items, ts) ← objectItems fuel ts
      return (.inl o :: items, ts)
    | ⟨.ident "data", _⟩ :: ts => do
      let (n, ts) ← name eof ts
      let (v, ts) ← match ts with
        | ⟨.hexString t, _⟩ :: ts => pure (Literal.hex t, ts)
        | ⟨.string t, _⟩ :: ts => pure (Literal.string t, ts)
        | ts => fail eof "a hex string or string literal" ts
      let (items, ts) ← objectItems fuel ts
      return (.inr ⟨n, v⟩ :: items, ts)
    | ts => fail eof "'object', 'data' or '}'" ts
end

/-- Runs `p` on all of `ts`: tokens left over are an error. -/
def whole {α : Type} (p : P α) (ts : List Tok) : Except Error α := do
  let (a, rest) ← p ts
  match rest with
  | [] => return a
  | ts => (fail eof "the end of the input" ts).map (·.1)

end

/-- Enough fuel for any input of `n` tokens: every three nested calls consume at least one token. -/
def fuelFor (n : Nat) : Nat := 4 * n + 4

/-- Lexes and parses `text` with `p`; errors are rendered with line and column. -/
def run {α : Type} (p : Nat → Nat → P α) (text : String) : Except String α :=
  let bytes := text.toByteArray.data.toList
  match lexBytes bytes with
  | .error e => .error (e.render text)
  | .ok ts =>
    match whole bytes.length (p bytes.length (fuelFor ts.length)) ts with
    | .error e => .error (e.render text)
    | .ok a => .ok a

/-- A Yul code block, `{ ... }`. -/
def parseBlock (text : String) : Except String (List Stmt) := run block text

/-- A Yul object, as `solc` prints it for `irOptimized`. -/
def parseObject (text : String) : Except String Object := run object text

end Ratsol.Yul.Parser
