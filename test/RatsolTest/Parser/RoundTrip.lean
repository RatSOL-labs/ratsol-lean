import Ratsol.Yul.RoundTrip

/-!
# Round-trip tests

The normalization keeps exactly what separates tokens, and the check rejects a tree that does not
print back as the text, so a parser that lost or moved code would be caught.
-/

namespace RatsolTest.Parser.RoundTrip

open Ratsol.Yul Ratsol.Yul.Cst

def bytes (s : String) : List UInt8 := s.toByteArray.data.toList

-- Whitespace goes, except one space between two words; comments count as whitespace.
example : normalize "a  b /* c */ (d)\n// x\n e" = bytes "a b(d)e" := by decide
example : normalize "let\tx :=\n 0x20" = bytes "let x:=0x20" := by decide
example : normalize "a/**/b" = bytes "a b" := by decide
-- String literals are kept byte for byte, including what looks like a comment or an escaped quote.
example : normalize "x := \"a  // b\\\" /* c\"  y" = bytes "x:=\"a  // b\\\" /* c\"y" := by decide

-- Different layouts of the same code read as the same tree.
def isOk {α : Type} : Except String α → Bool
  | .ok _ => true
  | .error _ => false

/-- The error message, if any. -/
def errorOf {α : Type} : Except String α → Option String
  | .ok _ => none
  | .error e => some e

example : isOk (readBlock "{let x:=add(1,2) if x{revert(0,0)}}") = true := by decide
example : isOk (readBlock "{\n  let x := add( 1 , 2 ) // sum\n  if x /* c */ { revert(0, 0) }\n}") =
    true := by decide
example : isOk (readObject
    "/// @use-src 0:\"a.sol\"\nobject \"C\" {\n code { { } }\n data \".m\" hex\"00\"\n}") = true := by
  decide

-- A tree that lost a statement, renamed a variable, or regrouped a block is rejected.
def failure (n : Nat) (near : String) : Option String :=
  some s!"round trip failed: the parsed code prints differently from the text, \
    after {n} bytes of normalized text, near '{near}'"

example : errorOf (checkRoundTrip "{ a() b() }" (Print.blockDoc [.exprStmt (.call "a" [])])) =
    failure 4 "{a()b()}" := by decide +kernel
example : errorOf (checkRoundTrip "{ let x := 1 }"
      (Print.blockDoc [.letDecl ["y"] (some (.lit (.number "1")))])) =
    failure 5 "{let x:=1}" := by decide +kernel
example : errorOf (checkRoundTrip "{ { a() } b() }"
      (Print.blockDoc [.block [.exprStmt (.call "a" []), .exprStmt (.call "b" [])]])) =
    failure 5 "{{a()}b()}" := by decide +kernel

end RatsolTest.Parser.RoundTrip
