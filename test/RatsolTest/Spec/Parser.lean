import Ratsol.Spec.Parser

/-!
# Specification parser tests

Each example is checked by the Lean kernel running the lexer and parser (`decide`): the text parses
to exactly the given tree, or fails with exactly the given message.
-/

namespace RatsolTest.Spec.Parser

open Ratsol.Spec.Syntax Ratsol.Spec.Parser

deriving instance DecidableEq for Except

set_option maxRecDepth 20000

/-- The expression of a one-clause specification `spec C { function f() { ensures e; } }`. -/
def expr (e : String) : Except String Expr :=
  match parse ("spec C { function f() { ensures " ++ e ++ "; } }") with
  | .ok ⟨_, _, [⟨_, _, _, _, [c], _⟩], _, _⟩ => .ok c.expr
  | .ok _ => .error "not one clause"
  | .error m => .error m

def n (x : String) : Expr := .name x

-- A whole file: functions, parameters, `returns`, clauses in the order written, and positions.
example : parse "spec Vault {\n function withdraw(uint256 amount) {\n  reverts_if msg.value != 0;\n  ensures balances[msg.sender] == old(balances[msg.sender]) - amount;\n }\n function balances(address a) returns (uint) { }\n}" =
    .ok ⟨"Vault", 5, [
      ⟨none, "withdraw", [⟨.uint 256, "amount"⟩], [], [
        ⟨.revertsIf, .bin .ne .value (.num 0), 52⟩,
        ⟨.ensures, .bin .eq (.index (n "balances") .sender)
          (.bin .sub (.old (.index (n "balances") .sender)) (n "amount")), 81⟩], 14⟩,
      ⟨none, "balances", [⟨.address, "a"⟩], [⟨.uint 256, ""⟩], [], 153⟩], [], []⟩ := by decide

-- Several return values, with names or without.
example : (parse "spec C { function f() returns (uint256 a, bool, int8 c) { } }").map
    (·.functions.map (·.returns)) = .ok [[⟨.uint 256, "a"⟩, ⟨.bool, ""⟩, ⟨.int 8, "c"⟩]] := by decide
example : parse "spec C { function f() returns () { } }" =
    .error "line 1, column 32: expected a type, found ')'" := by decide

-- An empty specification, and `requires`.
example : parse "spec C { }" = .ok ⟨"C", 5, [], [], []⟩ := by decide
example : parse "spec C { function f(bool b, uint8 x) { requires b; } }" =
    .ok ⟨"C", 5, [⟨none, "f", [⟨.bool, "b"⟩, ⟨.uint 8, "x"⟩], [], [⟨.requires, n "b", 39⟩], 9⟩], [], []⟩ := by decide

-- A function may be named like a keyword (a getter `result()`, say); a parameter may not (below).
example : parse "spec C { function result() { } }" = .ok ⟨"C", 5, [⟨none, "result", [], [], [], 9⟩], [], []⟩ := by
  decide

-- Ghost variables, invariants and functions, in any order; `update` clauses among the others.
example : parse "spec C {\n invariant sum(m) <= g;\n ghost uint256 g = 0;\n function f() {\n  update g = g + msg.value;\n  ensures true;\n }\n ghost uint h = 0x10;\n}" =
    .ok ⟨"C", 5, [⟨none, "f", [], [], [
        ⟨.update "g", .bin .add (n "g") .value, 73⟩, ⟨.ensures, .bool true, 101⟩], 56⟩],
      [⟨.uint 256, "g", 0, 34⟩, ⟨.uint 256, "h", 16, 119⟩],
      [⟨.invariant, .bin .le (.sum "m") (n "g"), 10⟩]⟩ := by decide

/-- The clauses of `f` in `spec C { function f() { clauses } }`, without their positions. -/
def clausesOf (clauses : String) : Except String (List (ClauseKind × Expr)) :=
  match parse ("spec C { function f() { " ++ clauses ++ " } }") with
  | .ok ⟨_, _, [f], _, _⟩ => .ok (f.clauses.map fun c => (c.kind, c.expr))
  | .ok _ => .error "not one function"
  | .error m => .error m

-- `emits`, with arguments or none, and with a condition or none; neither word is a keyword.
example : clausesOf "emits Paid(msg.sender, a - 1) if a > 1; emits Done(); ensures if == emits;" = .ok [
    (.emits "Paid" [.sender, .bin .sub (n "a") (.num 1)], .bin .gt (n "a") (.num 1)),
    (.emits "Done" [], .bool true), (.ensures, .bin .eq (n "if") (n "emits"))] := by decide
example : clausesOf "emits Paid;" = .error "line 1, column 35: expected '(', found ';'" := by decide
example : clausesOf "emits Paid(1,);" =
    .error "line 1, column 38: expected an expression, found ')'" := by decide
example : clausesOf "emits Paid(1) a;" = .error "line 1, column 39: expected ';', found 'a'" := by decide

-- `receive` and `fallback` blocks, whose names are not keywords.
example : parse "spec C { fallback() { requires true; } receive() { } function receive() { } }" =
    .ok ⟨"C", 5, [⟨some .fallback, "fallback", [], [], [⟨.requires, .bool true, 22⟩], 9⟩,
      ⟨some .receive, "receive", [], [], [], 39⟩, ⟨none, "receive", [], [], [], 53⟩], [], []⟩ := by decide
example : parse "spec C { fallback(bytes4 x) { } }" =
    .error "line 1, column 19: expected ')', found 'bytes4'" := by decide

-- `sum` is a sum only before `(`; otherwise it is a name like any other.
example : expr "sum(balances) + sum" = .ok (.bin .add (.sum "balances") (n "sum")) := by decide

-- Precedence: `*` over `+` over comparisons over `==` over `&&` over `||` over `?:` over `==>`.
example : expr "a + b * c < d == e && f || g" = .ok
    (.bin .or (.bin .and (.bin .eq (.bin .lt (.bin .add (n "a") (.bin .mul (n "b") (n "c"))) (n "d"))
      (n "e")) (n "f")) (n "g")) := by decide
example : expr "a || b ? c : d ==> e" = .ok
    (.bin .imp (.cond (.bin .or (n "a") (n "b")) (n "c") (n "d")) (n "e")) := by decide

-- `/` and `%` have the precedence of `*`, and the three associate to the left.
example : expr "a + b * c / d % e" = .ok (.bin .add (n "a")
    (.bin .mod (.bin .div (.bin .mul (n "b") (n "c")) (n "d")) (n "e"))) := by decide

-- `**` binds tighter than `*` and associates to the right.
example : expr "a * b ** c ** d / e" = .ok (.bin .div (.bin .mul (n "a")
    (.bin .pow (n "b") (.bin .pow (n "c") (n "d")))) (n "e")) := by decide
example : expr "a ** b * c + d" = .ok
    (.bin .add (.bin .mul (.bin .pow (n "a") (n "b")) (n "c")) (n "d")) := by decide

-- Left associativity of `-`, right associativity of `==>` and `?:`.
example : expr "a - b - c" = .ok (.bin .sub (.bin .sub (n "a") (n "b")) (n "c")) := by decide
example : expr "a ==> b ==> c" = .ok (.bin .imp (n "a") (.bin .imp (n "b") (n "c"))) := by decide
example : expr "a ? b : c ? d : e" = .ok (.cond (n "a") (n "b") (.cond (n "c") (n "d") (n "e"))) := by
  decide

-- Parentheses, `!`, indices, `type(T).max`, `true`, `result`.
example : expr "!(a && b) == !c" = .ok
    (.bin .eq (.not (.bin .and (n "a") (n "b"))) (.not (n "c"))) := by decide
example : expr "m[k][j] <= type(uint128).max" = .ok
    (.bin .le (.index (.index (n "m") (n "k")) (n "j")) (.max (.uint 128))) := by decide
example : expr "type(int24).min < type(int).max" = .ok
    (.bin .lt (.min (.int 24)) (.max (.int 256))) := by decide
example : expr "result == true" = .ok (.bin .eq .result (.bool true)) := by decide

-- `address(0)`, the only address written as a number.
example : expr "m[address(0)] == 0 && to != address(0x0)" = .ok
    (.bin .and (.bin .eq (.index (n "m") .zeroAddress) (.num 0)) (.bin .ne (n "to") .zeroAddress)) := by decide
example : expr "to != address(1)" =
    .error "line 1, column 39: expected address(this) or address(0)" := by decide
example : expr "to == address(x)" =
    .error "line 1, column 39: expected address(this) or address(0)" := by decide

-- `-e` is `0 - e`, and binds tighter than `*`.
example : expr "-a * b - -5" = .ok (.bin .sub (.bin .mul (.bin .sub (.num 0) (n "a")) (n "b"))
    (.bin .sub (.num 0) (.num 5))) := by decide

-- The body of `forall` extends as far to the right as possible.
example : expr "x && forall (address a) a != msg.sender ==> m[a] == old(m[a])" = .ok
    (.bin .and (n "x") (.all .address "a"
      (.bin .imp (.bin .ne (n "a") .sender) (.bin .eq (.index (n "m") (n "a")) (.old (.index (n "m") (n "a"))))))) := by
  decide

-- Members: a path after a name is a part of the name, and one after anything else is not. The name of a
-- member may be a keyword.
example : expr "limits.max.debt + s.m[k] - sum(s.m)" = .ok
    (.bin .sub (.bin .add (n "limits.max.debt") (.index (n "s.m") (n "k"))) (.sum "s.m")) := by decide
example : expr "m[k].a.old == result.debt" = .ok
    (.bin .eq (.member (.index (n "m") (n "k")) "a.old") (.member .result "debt")) := by decide
example : expr "m[k]." = .error "line 1, column 38: expected the name of a member, found ';'" := by decide
example : expr "x.1" = .error "line 1, column 35: expected the name of a member, found '1'" := by decide

-- The type of a parameter or of a return value may be a struct, by its name or its full name.
example : (parse "spec C { function f(P p, C.P q) returns (P) { } }").map
      (·.functions.map fun f => (f.params, f.returns)) =
    .ok [([⟨.struct "P", "p"⟩, ⟨.struct "C.P", "q"⟩], [⟨.struct "P", ""⟩])] := by decide
example : parse "spec C { ghost P g = 0; }" =
    .error "line 1, column 16: expected a type (uintN, intN, bytesN, address or bool), found 'P'" := by decide

-- Errors, with a line and column.
example : parse "spec C { function f() { ensures x } }" =
    .error "line 1, column 35: expected ';', found '}'" := by decide
example : parse "spec C { function f() { ensures a + ; } }" =
    .error "line 1, column 37: expected an expression, found ';'" := by decide
example : parse "spec C { function f(int7 x) { } }" =
    .error "line 1, column 21: expected a type (uintN, intN, bytesN, address or bool), found 'int7'" := by decide
example : parse "spec C { function f(uint7 x) { } }" =
    .error "line 1, column 21: expected a type (uintN, intN, bytesN, address or bool), found 'uint7'" := by decide
example : parse "spec C { function f() { ensures type(int8).mean; } }" =
    .error "line 1, column 44: expected 'max' or 'min', found 'mean'" := by decide
example : parse "spec C { function f() { ensures old == 1; } }" =
    .error "line 1, column 37: expected '(', found '=='" := by decide
example : parse "spec C { function f() { ensures msg.data; } }" =
    .error "line 1, column 33: expected msg.sender or msg.value" := by decide
example : parse "spec C { function f(uint8 old) { } }" =
    .error "line 1, column 27: expected a name, found the keyword 'old'" := by decide
example : parse "spec C { function f() { assert x; } }" =
    .error "line 1, column 25: expected '}', found 'assert'" := by decide
example : parse "spec C { } spec D { }" =
    .error "line 1, column 12: expected the end of the input, found 'spec'" := by decide
example : parse "spec C {" = .error "line 1, column 9: expected '}', found the end of the input" := by
  decide
example : parse "spec C { ghost uint256 g; }" =
    .error "line 1, column 25: expected '=', found ';'" := by decide
example : parse "spec C { ghost uint256 g = x; }" =
    .error "line 1, column 28: expected a number, found 'x'" := by decide
example : parse "spec C { function f() { update g += 1; } }" =
    .error "line 1, column 34: expected '=', found '+'" := by decide
example : expr "sum(m[a])" = .error "line 1, column 38: expected ')', found '['" := by decide

end RatsolTest.Spec.Parser
