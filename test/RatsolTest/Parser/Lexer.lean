import Ratsol.Yul.Lexer

/-!
# Lexer tests

Each example is checked by the Lean kernel running the lexer (`decide`).
-/

namespace RatsolTest.Parser.Lexer

open Ratsol.Yul.Lexer

deriving instance DecidableEq for Except

/-- The tokens of `text` without their offsets, or the error message. -/
def tokens (text : String) : Except String (List Token) :=
  match lex text with
  | .ok ts => .ok (ts.map (·.token))
  | .error e => .error (e.render text)

example : tokens "let x := add(0x20, 32)" =
    .ok [.ident "let", .ident "x", .sym ":=", .ident "add", .sym "(", .number "0x20", .sym ",",
      .number "32", .sym ")"] := by decide

example : tokens "function f(a, b) -> r { leave }" =
    .ok [.ident "function", .ident "f", .sym "(", .ident "a", .sym ",", .ident "b", .sym ")",
      .sym "->", .ident "r", .sym "{", .ident "leave", .sym "}"] := by decide

-- Identifiers may contain `.` and `$` (but not start with `.` or a digit).
example : tokens "$a.b_1 _" = .ok [.ident "$a.b_1", .ident "_"] := by decide

-- Comments are skipped, including `solc`'s source locations, which hold braces and quotes.
example : tokens "/// @src 0:64:285  \"contract Owner {...\"\nx /** @src 0:1:2 \"}\" */ y // z\n" =
    .ok [.ident "x", .ident "y"] := by decide

-- String literals keep their escapes; `\"` does not end the literal.
example : tokens "\"a\\\"b\\x41\"" = .ok [.string "a\\\"b\\x41"] := by decide
example : tokens "hex\"00ff\" hex\"\"" = .ok [.hexString "00ff", .hexString ""] := by decide

-- Offsets are byte offsets of each token's first byte.
example : (lex "  a /* c */ 12").map (·.map (·.pos)) = .ok [2, 12] := by decide

-- Errors name the line and column.
example : tokens "a\n  1b" = .error "line 2, column 3: invalid number literal" := by decide
example : tokens "0x" = .error "line 1, column 1: invalid number literal" := by decide
example : tokens "x :u256" =
    .error "line 1, column 3: unexpected ':' (typed identifiers are not supported)" := by decide
example : tokens "a /* b" = .error "line 1, column 3: unterminated comment" := by decide
example : tokens "\"ab" = .error "line 1, column 1: unterminated string literal" := by decide
example : tokens "\"a\nb\"" = .error "line 1, column 1: line break in a string literal" := by decide
example : tokens "hex\"abc\"" = .error "line 1, column 1: invalid hex string literal" := by decide
example : tokens "a = b" = .error "line 1, column 3: unexpected character '='" := by decide
example : tokens "a é" = .error "line 1, column 3: non-ASCII byte outside a comment" := by decide
example : tokens "// é\na /* é */" = .ok [.ident "a"] := by decide

end RatsolTest.Parser.Lexer
