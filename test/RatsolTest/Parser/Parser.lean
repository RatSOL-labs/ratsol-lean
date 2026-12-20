import Ratsol.Yul.Parser

/-!
# Parser tests

Each example is checked by running the parser (`rfl`): the text parses to exactly the given tree,
or fails with exactly the given message.
-/

namespace RatsolTest.Parser.Parser

open Ratsol.Yul.Cst Ratsol.Yul.Parser

def num (t : String) : Expr := .lit (.number t)

example : parseBlock "{ let x := add(1, 0x20) let y, z let w }" = .ok
    [.letDecl ["x"] (some (.call "add" [num "1", num "0x20"])), .letDecl ["y", "z"] none,
     .letDecl ["w"] none] := by rfl

-- An assignment is not a declaration.
example : parseBlock "{ x := 1 a, b := f() }" = .ok
    [.assign ["x"] (num "1"), .assign ["a", "b"] (.call "f" [])] := by rfl

example : parseBlock "{ sstore(0, \"ab\\\"c\") pop(hex\"00ff\") pop(true) pop(false) }" = .ok
    [.exprStmt (.call "sstore" [num "0", .lit (.string "ab\\\"c")]),
     .exprStmt (.call "pop" [.lit (.hex "00ff")]),
     .exprStmt (.call "pop" [.lit (.bool true)]),
     .exprStmt (.call "pop" [.lit (.bool false)])] := by rfl

example : parseBlock "{ if lt(a, b) { revert(0, 0) } { } }" = .ok
    [.ifStmt (.call "lt" [.var "a", .var "b"]) [.exprStmt (.call "revert" [num "0", num "0"])],
     .block []] := by rfl

-- A missing `default` and an empty one are different.
example : parseBlock "{ switch x case 0 { } case \"a\" { leave } switch y default { } }" = .ok
    [.switchStmt (.var "x") [(.number "0", []), (.string "a", [.leaveStmt])] none,
     .switchStmt (.var "y") [] (some [])] := by rfl

example : parseBlock "{ for { let i := 0 } lt(i, 3) { i := add(i, 1) } { continue break } }" = .ok
    [.forLoop [.letDecl ["i"] (some (num "0"))] (.call "lt" [.var "i", num "3"])
      [.assign ["i"] (.call "add" [.var "i", num "1"])] [.continueStmt, .breakStmt]] := by rfl

-- Function definitions stay where they are written.
example : parseBlock "{ { f() } function f() { } function g(a, b) -> r, s { r := a } }" = .ok
    [.block [.exprStmt (.call "f" [])], .funDef "f" [] [] [],
     .funDef "g" ["a", "b"] ["r", "s"] [.assign ["r"] (.var "a")]] := by rfl

-- Nested calls.
example : parseBlock "{ mstore(0, shl(224, not(0))) }" = .ok
    [.exprStmt (.call "mstore" [num "0", .call "shl" [num "224", .call "not" [num "0"]]])] := by rfl

-- Errors: the whole text fails, with a line and column.
example : parseBlock "{ let x := }" = .error "line 1, column 12: expected an expression, found '}'" := by
  rfl
example : parseBlock "{ switch x }" =
    .error "line 1, column 3: a switch needs at least one case or a default" := by rfl
example : parseBlock "{ let if := 1 }" =
    .error "line 1, column 7: expected an identifier, found the keyword 'if'" := by rfl
example : parseBlock "{ f(1 2) }" = .error "line 1, column 7: expected ',' or ')', found '2'" := by rfl
example : parseBlock "{ x }" = .error "line 1, column 5: expected ':=', found '}'" := by rfl
example : parseBlock "{ 1 }" = .error "line 1, column 3: expected a statement, found '1'" := by rfl
example : parseBlock "{ f() " =
    .error "line 1, column 7: expected a statement, found the end of the input" := by rfl
example : parseBlock "{ } }" = .error "line 1, column 5: expected the end of the input, found '}'" := by
  rfl
example : parseBlock "{ case 1 { } }" =
    .error "line 1, column 3: expected an identifier, found the keyword 'case'" := by rfl
example : parseBlock "{ pop(if(1)) }" =
    .error "line 1, column 7: expected a function name, found the keyword 'if'" := by rfl
-- Lexer errors come through as well.
example : parseBlock "{ x := 0x }" = .error "line 1, column 8: invalid number literal" := by rfl

-- The object notation: code, then nested objects and data, in order.
example : parseObject
    "object \"C\" { code { { } } object \"C_deployed\" { code { stop() } data \".metadata\" hex\"a1\" } data \"d\" \"x\" }" =
    .ok (.mk "C" [.block []]
      [.inl (.mk "C_deployed" [.exprStmt (.call "stop" [])] [.inr ⟨".metadata", .hex "a1"⟩]),
       .inr ⟨"d", .string "x"⟩]) := by rfl

example : parseObject "object \"C\" { code { } data \"d\" 1 }" =
    .error "line 1, column 32: expected a hex string or string literal, found '1'" := by rfl
example : parseObject "object \"C\" { }" = .error "line 1, column 14: expected 'code', found '}'" := by rfl

end RatsolTest.Parser.Parser
