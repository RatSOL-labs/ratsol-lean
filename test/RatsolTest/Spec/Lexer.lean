import Ratsol.Spec.Lexer

/-!
# Specification lexer tests

Each example is checked by the Lean kernel running the lexer (`decide`).
-/

namespace RatsolTest.Spec.Lexer

open Ratsol.Spec.Lexer

deriving instance DecidableEq for Except

/-- The tokens of `text` without their offsets, or the error message. -/
def tokens (text : String) : Except String (List Token) :=
  match lex text with
  | .ok ts => .ok (ts.map (·.token))
  | .error e => .error (e.render text)

example : tokens "ensures balances[msg.sender] >= old(x) + 0x1F;" =
    .ok [.ident "ensures", .ident "balances", .sym "[", .ident "msg", .sym ".", .ident "sender",
      .sym "]", .sym ">=", .ident "old", .sym "(", .ident "x", .sym ")", .sym "+", .number 31,
      .sym ";"] := by decide

-- The longest symbol wins: `==>` is one token, `= =` is not a symbol.
example : tokens "a ==> b == c != !d <= e < f && g || h ? i : j" =
    .ok [.ident "a", .sym "==>", .ident "b", .sym "==", .ident "c", .sym "!=", .sym "!", .ident "d",
      .sym "<=", .ident "e", .sym "<", .ident "f", .sym "&&", .ident "g", .sym "||", .ident "h",
      .sym "?", .ident "i", .sym ":", .ident "j"] := by decide

-- `/` is a symbol unless it starts a comment.
example : tokens "a / b % c /* d */ / e // f" =
    .ok [.ident "a", .sym "/", .ident "b", .sym "%", .ident "c", .sym "/", .ident "e"] := by decide

-- `**` is one token, `* *` is two.
example : tokens "2 ** a * * b" =
    .ok [.number 2, .sym "**", .ident "a", .sym "*", .sym "*", .ident "b"] := by decide

-- `=` alone is a symbol too, for `ghost` and `update`.
example : tokens "x = y == z" = .ok [.ident "x", .sym "=", .ident "y", .sym "==", .ident "z"] := by
  decide

-- Comments are skipped; they may hold any UTF-8 text.
example : tokens "// note: ≥\nx /* a */ y /** ** */ z" = .ok [.ident "x", .ident "y", .ident "z"] := by
  decide

-- Numbers: decimal and hexadecimal (either case), as values.
example : tokens "0 255 0xff 0xFF 0x00" =
    .ok [.number 0, .number 255, .number 255, .number 255, .number 0] := by decide

-- Offsets are byte offsets of each token's first byte.
example : (lex "f(x_1)").map (·.map (·.pos)) = .ok [0, 1, 2, 5] := by decide

-- Errors, with a line and column.
example : tokens "a\n  # b" = .error "line 2, column 3: unexpected character '#'" := by decide
example : tokens "12ab" = .error "line 1, column 1: invalid number literal" := by decide
example : tokens "0x" = .error "line 1, column 1: invalid number literal" := by decide
example : tokens "x /* y" = .error "line 1, column 3: unterminated comment" := by decide
example : tokens "a ≥ b" = .error "line 1, column 3: non-ASCII byte outside a comment" := by decide
example : tokens "$a" = .error "line 1, column 1: unexpected character '$'" := by decide

end RatsolTest.Spec.Lexer
