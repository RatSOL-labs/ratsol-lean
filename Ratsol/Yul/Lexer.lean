/-!
# Yul lexer

`lex` splits Yul text into tokens: identifiers, numbers, string and hex string literals, and the
symbols `{ } ( ) , := ->`. Whitespace and comments (`// ...` to the end of the line, `/* ... */`)
are skipped; `solc` puts source locations in such comments.

The lexer works on the UTF-8 bytes of the text and is defined by structural recursion (on a fuel
bound by the input length), so that the Lean kernel can run it: a theorem such as
`parse text = .ok ast` is then checked by evaluation, without trusting compiled code.

Outside comments the text must be ASCII. A string literal keeps its escape sequences undecoded;
`Ratsol.Yul.Lower` decodes them.
-/

namespace Ratsol.Yul.Lexer

inductive Token where
  | ident (name : String)
  /-- A decimal or `0x` hexadecimal number, as written. -/
  | number (text : String)
  /-- `"..."`: the bytes between the quotes, escape sequences not decoded. -/
  | string (text : String)
  /-- `hex"..."`: the hex digits between the quotes. -/
  | hexString (text : String)
  /-- One of `{ } ( ) , := ->`. -/
  | sym (s : String)
  deriving Repr, DecidableEq, Inhabited

/-- A token and the byte offset of its first byte in the input. -/
structure Tok where
  token : Token
  pos : Nat
  deriving Repr, DecidableEq, Inhabited

/-- A lexing or parsing error at a byte offset of the input. -/
structure Error where
  pos : Nat
  msg : String
  deriving Repr, DecidableEq, Inhabited

def isSpace (b : UInt8) : Bool := b == 32 || b == 9 || b == 10 || b == 13
def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57
def isHexDigit (b : UInt8) : Bool := isDigit b || (97 ≤ b && b ≤ 102) || (65 ≤ b && b ≤ 70)
def isIdStart (b : UInt8) : Bool := (97 ≤ b && b ≤ 122) || (65 ≤ b && b ≤ 90) || b == 95 || b == 36
def isIdPart (b : UInt8) : Bool := isIdStart b || isDigit b || b == 46
def isAscii (b : UInt8) : Bool := b < 128

/-- ASCII bytes as a string. -/
def asciiString (bs : List UInt8) : String := String.ofList (bs.map fun b => Char.ofNat b.toNat)

/-- After `/*`: the length of the comment body including the closing `*/`, and what follows it.
    `none` if the comment is not closed. -/
def skipBlockComment : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | 42 :: 47 :: rest => some (2, rest)
  | _ :: rest => (skipBlockComment rest).map fun (n, r) => (n + 1, r)

/-- After an opening `"`: the raw contents up to the closing `"` and what follows it. A backslash
    takes the next byte with it, so `\"` does not close the literal. A line break, a non-ASCII byte
    or a missing closing quote is an error, reported at `start`, the offset of the literal. -/
def scanString (start : Nat) : List UInt8 → Except Error (List UInt8 × List UInt8)
  | [] => .error ⟨start, "unterminated string literal"⟩
  | 34 :: rest => .ok ([], rest)
  | 92 :: b :: rest =>
    if b == 10 || b == 13 then .error ⟨start, "line break in a string literal"⟩
    else if !isAscii b then .error ⟨start, "non-ASCII byte in a string literal"⟩
    else (scanString start rest).map fun (s, r) => (92 :: b :: s, r)
  | b :: rest =>
    if b == 10 || b == 13 then .error ⟨start, "line break in a string literal"⟩
    else if !isAscii b then .error ⟨start, "non-ASCII byte in a string literal"⟩
    else (scanString start rest).map fun (s, r) => (b :: s, r)

/-- Splits the input into tokens. `fuel` bounds the number of steps; every step consumes at least
    one byte, so `bytes.length + 1` is enough (see `lex`). -/
def lexAux : Nat → List UInt8 → Nat → List Tok → Except Error (List Tok)
  | 0, _, pos, _ => .error ⟨pos, "lexer ran out of fuel"⟩
  | _ + 1, [], _, acc => .ok acc.reverse
  | fuel + 1, b :: bs, pos, acc =>
    let sym (s : String) (n : Nat) (rest : List UInt8) :=
      lexAux fuel rest (pos + n) (⟨.sym s, pos⟩ :: acc)
    if isSpace b then lexAux fuel bs (pos + 1) acc
    else match b, bs with
    | 47, 47 :: rest =>
      let (line, rest) := rest.span (· != 10)
      lexAux fuel rest (pos + 2 + line.length) acc
    | 47, 42 :: rest =>
      match skipBlockComment rest with
      | none => .error ⟨pos, "unterminated comment"⟩
      | some (n, rest) => lexAux fuel rest (pos + 2 + n) acc
    | 34, rest =>
      match scanString pos rest with
      | .error e => .error e
      | .ok (s, rest) => lexAux fuel rest (pos + s.length + 2) (⟨.string (asciiString s), pos⟩ :: acc)
    | 123, rest => sym "{" 1 rest
    | 125, rest => sym "}" 1 rest
    | 40, rest => sym "(" 1 rest
    | 41, rest => sym ")" 1 rest
    | 44, rest => sym "," 1 rest
    | 58, 61 :: rest => sym ":=" 2 rest
    | 45, 62 :: rest => sym "->" 2 rest
    | 58, _ => .error ⟨pos, "unexpected ':' (typed identifiers are not supported)"⟩
    | _, _ =>
      if isDigit b then
        let (digits, rest) :=
          match b, bs with
          | 48, 120 :: rest => let (h, r) := rest.span isHexDigit; (48 :: 120 :: h, r)
          | _, _ => let (d, r) := bs.span isDigit; (b :: d, r)
        match rest with
        | c :: _ =>
          if isIdPart c || digits == [48, 120] then .error ⟨pos, "invalid number literal"⟩
          else lexAux fuel rest (pos + digits.length) (⟨.number (asciiString digits), pos⟩ :: acc)
        | [] =>
          if digits == [48, 120] then .error ⟨pos, "invalid number literal"⟩
          else lexAux fuel rest (pos + digits.length) (⟨.number (asciiString digits), pos⟩ :: acc)
      else if isIdStart b then
        let (name, rest) := bs.span isIdPart
        let name := b :: name
        match name, rest with
        | [104, 101, 120], 34 :: rest =>  -- hex"..."
          match scanString pos rest with
          | .error e => .error e
          | .ok (s, rest) =>
            if s.all isHexDigit && s.length % 2 == 0 then
              lexAux fuel rest (pos + s.length + 5) (⟨.hexString (asciiString s), pos⟩ :: acc)
            else .error ⟨pos, "invalid hex string literal"⟩
        | _, _ => lexAux fuel rest (pos + name.length) (⟨.ident (asciiString name), pos⟩ :: acc)
      else if isAscii b then .error ⟨pos, s!"unexpected character '{Char.ofNat b.toNat}'"⟩
      else .error ⟨pos, "non-ASCII byte outside a comment"⟩

/-- The tokens of `bytes`, with their byte offsets. -/
def lexBytes (bytes : List UInt8) : Except Error (List Tok) :=
  lexAux (bytes.length + 1) bytes 0 []

/-- The tokens of `text`, with their byte offsets. -/
def lex (text : String) : Except Error (List Tok) :=
  lexBytes text.toByteArray.data.toList

/-- Line and column (both from 1) of a byte offset. -/
def lineCol (text : String) (pos : Nat) : Nat × Nat :=
  let before := (text.toByteArray.data.toList.take pos)
  let line := before.count 10 + 1
  let col := (before.reverse.takeWhile (· != 10)).length + 1
  (line, col)

/-- An error as `line L, column C: message`. -/
def Error.render (text : String) (e : Error) : String :=
  let (l, c) := lineCol text e.pos
  s!"line {l}, column {c}: {e.msg}"

end Ratsol.Yul.Lexer
