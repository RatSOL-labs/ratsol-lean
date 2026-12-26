import EvmYul.Yul.Interpreter

/-!
# `switch` on a value that is not known

The interpreter finds the case to run with `List.find?`, which `simp` evaluates only when the value is
a literal, as the selector of a call is. The power function `solc` writes has a `switch` on the base,
an argument. `exec_switch` states a `switch` as one `if` per case instead, in the order of the cases:
`vc_simp` takes the case it can decide, and stops at an `if` it cannot, so that the proof splits there.
It does so only for a `switch` on a variable (`exec_switch_var`).
-/

namespace Ratsol.VC

open EvmYul EvmYul.Yul EvmYul.Yul.Ast

/-- Runs the first of `cases` whose value is `v`, or `default` if there is none. The conditions are
    `v = c`, not `c = v`: as a rewrite rule, the condition of the case taken replaces an argument by
    the literal. -/
def execCases (fuel : Nat) (default : List Stmt) (code : Option YulContract) (s : Yul.State)
    (v : UInt256) : List (UInt256 × List Stmt) → Except Yul.Exception Yul.State
  | [] => exec fuel (.Block default) code s
  | (c, body) :: cases =>
    if v = c then exec fuel (.Block body) code s else execCases fuel default code s v cases

theorem execCases_nil (fuel : Nat) (default : List Stmt) (code : Option YulContract)
    (s : Yul.State) (v : UInt256) :
    execCases fuel default code s v [] = exec fuel (.Block default) code s := rfl

theorem execCases_cons (fuel : Nat) (default : List Stmt) (code : Option YulContract)
    (s : Yul.State) (v c : UInt256) (body : List Stmt) (cases : List (UInt256 × List Stmt)) :
    execCases fuel default code s v ((c, body) :: cases)
      = if v = c then exec fuel (.Block body) code s
        else execCases fuel default code s v cases := rfl

/-- A `switch` evaluates its value, then runs a case. -/
theorem exec_switch (fuel : Nat) (e : Expr) (cases : List (UInt256 × List Stmt))
    (default : List Stmt) (code : Option YulContract) (s : Yul.State) :
    exec (fuel + 1) (.Switch e cases default) code s
      = match eval fuel e code s with
        | .error err => .error err
        | .ok (s', v) => execCases fuel default code s' v cases := by
  rw [exec]
  rcases eval fuel e code s with err | ⟨s', v⟩
  · rfl
  · dsimp only
    induction cases with
    | nil => rfl
    | cons c cases ih =>
      rw [execCases_cons, ← ih]
      by_cases h : c.1 = v
      · rw [List.find?_cons_of_pos (by simpa using h), ite_eq_left h.symm]
      · rw [List.find?_cons_of_neg (by simpa using h), ite_eq_right (Ne.symm h)]

/-- `exec_switch` for a `switch` on a variable, the form `vc_simp` uses. A `switch` on anything else,
    such as the selector or the comparison of an `if`/`else`, is left to the interpreter's definition,
    which `simp` can evaluate: with `exec_switch` there too, the proofs of some contracts needed
    several times the memory. -/
theorem exec_switch_var (fuel : Nat) (x : Identifier) (cases : List (UInt256 × List Stmt))
    (default : List Stmt) (code : Option YulContract) (s : Yul.State) :
    exec (fuel + 1) (.Switch (.Var x) cases default) code s
      = match eval fuel (.Var x) code s with
        | .error err => .error err
        | .ok (s', v) => execCases fuel default code s' v cases :=
  exec_switch fuel (.Var x) cases default code s

end Ratsol.VC
