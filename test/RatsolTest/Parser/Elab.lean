import Ratsol.Yul.Elab
import Ratsol.Tactic.KernelRfl

/-!
# `yul_runtime%` tests

A contract defined with `yul_runtime%` is the term `<s ... >` would give, and the kernel confirms
that `readRuntime` reads its text as that contract.
-/

namespace RatsolTest.Parser.Elab

open EvmYul.Yul.Ast EvmYul.Yul.Notation Ratsol.Yul

def text : String :=
  "object \"C\" { code { } object \"C_deployed\" { code {
    { sstore(0, f(0x01)) }
    function f(x) -> r { r := g(x) }
    function g(y) -> s { s := y }
  } } }"

def code : YulContract := yul_runtime% text

theorem code_read : readRuntime text = .ok code := by kernel_rfl

-- The same terms as EVMYulLean's notation.
example : code.dispatcher = <s { sstore(0, f(1)) } > := rfl
example : code.functions = ((∅ : Finmap _).insert "f" <f function f(x) -> r { r := g(x) } >).insert "g"
    <f function g(y) -> s { s := y } > := rfl

/-- error: yul_runtime%: call of undefined function 'h' -/
#guard_msgs in
example : YulContract := yul_runtime% "object \"C\" { code { } object \"D\" { code { { h() } } } }"

/-- error: yul_runtime%: line 1, column 41: expected '{', found 'stop' -/
#guard_msgs in
example : YulContract := yul_runtime% "object \"C\" { code { } object \"D\" { code stop() } }"

end RatsolTest.Parser.Elab
