import Ratsol.Yul.Parser
import Ratsol.Yul.Print

/-!
# Round trip: the parsed tree prints back as the text

`readBlock` and `readObject` parse Yul text and then check the result: the tree, printed again
(`Ratsol.Yul.Print`), must equal the text after normalization. Normalization (`normalize`) removes
comments and whitespace, except for one space where whitespace separates two words (identifiers,
keywords, numbers); string literals are kept byte for byte. So the check fails if the parser
dropped, added, reordered or regrouped anything, and passes whatever the layout of the text.

The normalization is a separate byte-level scan, independent of the lexer, and like the parser it
is structurally recursive, so the kernel can run the whole check on a concrete text.
-/

namespace Ratsol.Yul

open Ratsol.Yul.Lexer (isSpace isIdPart)

namespace RoundTrip

/-- Where the scan is: in code, in a string literal (just after a backslash), or in a comment
    (just after a `*`). -/
inductive Mode where
  | code
  | str
  | strEscape
  | lineComment
  | blockComment
  deriving DecidableEq

/-- One pass over the bytes. `word`: the last byte kept ends a word. `gap`: whitespace or a comment
    since then. -/
def norm : Mode → Bool → Bool → List UInt8 → List UInt8
  | _, _, _, [] => []
  | .code, w, _, 47 :: 47 :: rest => norm .lineComment w true rest
  | .code, w, _, 47 :: 42 :: rest => norm .blockComment w true rest
  | .code, _, _, 34 :: rest => 34 :: norm .str false false rest
  | .code, w, g, b :: rest =>
    if isSpace b then norm .code w true rest
    else
      let word := isIdPart b
      (if g && w && word then [32, b] else [b]) ++ norm .code word false rest
  | .str, _, _, 92 :: rest => 92 :: norm .strEscape false false rest
  | .str, _, _, 34 :: rest => 34 :: norm .code false false rest
  | .str, _, _, b :: rest => b :: norm .str false false rest
  | .strEscape, _, _, b :: rest => b :: norm .str false false rest
  | .lineComment, w, _, 10 :: rest => norm .code w true rest
  | .lineComment, w, _, _ :: rest => norm .lineComment w true rest
  | .blockComment, w, _, 42 :: 47 :: rest => norm .code w true rest
  | .blockComment, w, _, _ :: rest => norm .blockComment w true rest

end RoundTrip

/-- The bytes of `text` without comments, and without whitespace except one space between two
    words. -/
def normalizeBytes (bytes : List UInt8) : List UInt8 :=
  RoundTrip.norm .code false false bytes

/-- `normalizeBytes` of the UTF-8 encoding of `text`. -/
def normalize (text : String) : List UInt8 := normalizeBytes text.toByteArray.data.toList

/-- The bytes of the printed pieces `doc`, joined. -/
def docBytes (doc : Print.Doc) : List UInt8 := doc.flatMap (·.toByteArray.data.toList)

/-- Number of leading elements two lists share. -/
def commonPrefix : List UInt8 → List UInt8 → Nat
  | a :: as, b :: bs => if a = b then commonPrefix as bs + 1 else 0
  | _, _ => 0

/-- Succeeds if the printed pieces `printed` and `text` are equal after normalization; otherwise
    says where they differ, in the normalized text. -/
def checkRoundTrip (text : String) (printed : Print.Doc) : Except String Unit :=
  let a := normalize text
  let b := normalizeBytes (docBytes printed)
  if a = b then .ok ()
  else
    let n := commonPrefix a b
    let near := Lexer.asciiString ((a.drop (n - min n 20)).take 40)
    .error s!"round trip failed: the parsed code prints differently from the text, \
      after {n} bytes of normalized text, near '{near}'"

/-- Parses a Yul code block and checks the round trip. -/
def readBlock (text : String) : Except String (List Cst.Stmt) := do
  let b ← Parser.parseBlock text
  checkRoundTrip text (Print.blockDoc b)
  return b

/-- Parses a Yul object and checks the round trip. -/
def readObject (text : String) : Except String Cst.Object := do
  let o ← Parser.parseObject text
  checkRoundTrip text (Print.objectDoc o)
  return o

end Ratsol.Yul
