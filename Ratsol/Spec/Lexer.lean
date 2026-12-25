import Ratsol.Yul.Lexer

/-!
# Specification lexer

`lex` splits a specification into tokens: identifiers, numbers and symbols. Whitespace and comments
(`// ...` to the end of the line, `/* ... */`) are skipped. Keywords such as `function` and
`ensures` are identifiers here; the parser tells them apart.

Like the Yul lexer, it works on the UTF-8 bytes of the text by structural recursion (on a fuel bound
by the input length), so the Lean kernel can run it. Outside comments the text must be ASCII. Errors
carry a byte offset, shown as a line and column with `Ratsol.Yul.Lexer.Error.render`.
-/

namespace Ratsol.Spec.Lexer

open Ratsol.Yul.Lexer (Error isSpace isDigit isHexDigit isAscii asciiString skipBlockComment)

inductive Token where
  | ident (name : String)
  /-- A decimal or `0x` hexadecimal number, as its value. -/
  | number (value : Nat)
  /-- One of `{ } ( ) [ ] , ; . ? : == != <= >= < > + - * / % ! && || ==> =`. -/
  | sym (s : String)
  deriving Repr, DecidableEq, Inhabited

/-- A token and the byte offset of its first byte in the input. -/
structure Tok where
  token : Token
  pos : Nat
  deriving Repr, DecidableEq, Inhabited

def isIdStart (b : UInt8) : Bool := (97 ≤ b && b ≤ 122) || (65 ≤ b && b ≤ 90) || b == 95
def isIdPart (b : UInt8) : Bool := isIdStart b || isDigit b

def hexDigit (b : UInt8) : Nat :=
  if isDigit b then b.toNat - 48 else if b ≤ 70 then b.toNat - 55 else b.toNat - 87

def decValue (ds : List UInt8) : Nat := ds.foldl (fun n d => 10 * n + (d.toNat - 48)) 0
def hexValue (ds : List UInt8) : Nat := ds.foldl (fun n d => 16 * n + hexDigit d) 0

/-- The symbols, longest first, so that `==>` is not read as `==` followed by `>`, or
    `**` as two `*`. -/
def symbols : List (List UInt8 × String) :=
  [([61, 61, 62], "==>"), ([61, 61], "=="), ([33, 61], "!="), ([60, 61], "<="), ([62, 61], ">="),
   ([38, 38], "&&"), ([124, 124], "||"), ([42, 42], "**"),
   ([123], "{"), ([125], "}"), ([40], "("), ([41], ")"), ([91], "["), ([93], "]"), ([44], ","),
   ([59], ";"), ([46], "."), ([63], "?"), ([58], ":"), ([60], "<"), ([62], ">"), ([43], "+"),
   ([45], "-"), ([42], "*"), ([47], "/"), ([37], "%"),
   ([33], "!"), ([61], "=")]

/-- The first symbol `bytes` starts with, its length, and what follows it. -/
def symbolAt (bytes : List UInt8) : Option (String × Nat × List UInt8) :=
  (symbols.find? fun (s, _) => s.isPrefixOf bytes).map fun (s, name) => (name, s.length, bytes.drop s.length)

/-- Splits the input into tokens. `fuel` bounds the number of steps; every step consumes at least
    one byte, so `bytes.length + 1` is enough (see `lex`). -/
def lexAux : Nat → List UInt8 → Nat → List Tok → Except Error (List Tok)
  | 0, _, pos, _ => .error ⟨pos, "lexer ran out of fuel"⟩
  | _ + 1, [], _, acc => .ok acc.reverse
  | fuel + 1, b :: bs, pos, acc =>
    if isSpace b then lexAux fuel bs (pos + 1) acc
    else match b, bs with
    | 47, 47 :: rest =>
      let (line, rest) := rest.span (· != 10)
      lexAux fuel rest (pos + 2 + line.length) acc
    | 47, 42 :: rest =>
      match skipBlockComment rest with
      | none => .error ⟨pos, "unterminated comment"⟩
      | some (n, rest) => lexAux fuel rest (pos + 2 + n) acc
    | _, _ =>
      if isDigit b then
        let (digits, value, rest) :=
          match b, bs with
          | 48, 120 :: rest => let (h, r) := rest.span isHexDigit; (48 :: 120 :: h, hexValue h, r)
          | _, _ => let (d, r) := bs.span isDigit; (b :: d, decValue (b :: d), r)
        let glued := match rest with
          | c :: _ => isIdPart c
          | [] => false
        if digits == [48, 120] || glued then .error ⟨pos, "invalid number literal"⟩
        else lexAux fuel rest (pos + digits.length) (⟨.number value, pos⟩ :: acc)
      else if isIdStart b then
        let (name, rest) := bs.span isIdPart
        lexAux fuel rest (pos + name.length + 1) (⟨.ident (asciiString (b :: name)), pos⟩ :: acc)
      else match symbolAt (b :: bs) with
        | some (s, n, rest) => lexAux fuel rest (pos + n) (⟨.sym s, pos⟩ :: acc)
        | none =>
          if isAscii b then .error ⟨pos, s!"unexpected character '{Char.ofNat b.toNat}'"⟩
          else .error ⟨pos, "non-ASCII byte outside a comment"⟩

/-- The tokens of `text`, with their byte offsets. -/
def lex (text : String) : Except Error (List Tok) :=
  let bytes := text.toByteArray.data.toList
  lexAux (bytes.length + 1) bytes 0 []

end Ratsol.Spec.Lexer
