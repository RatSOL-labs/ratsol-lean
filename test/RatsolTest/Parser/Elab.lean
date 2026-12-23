import Ratsol.Yul.Elab
import Ratsol.Tactic.KernelRfl

/-!
# `yul_runtime%` and `yul_creation%` tests

A contract defined with `yul_runtime%` is the term `<s ... >` would give, and the kernel confirms
that `readRuntime` reads its text as that contract; the same for `yul_creation%` and
`readCreation`.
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

/-- Creation code reads its own bytes; `yul_creation%` takes the outer object's code. -/
def creationText : String :=
  "object \"C\" { code { { let n := datasize(\"C_deployed\") \
    datacopy(0, dataoffset(\"C_deployed\"), n) return(0, n) } } \
    object \"C_deployed\" { code { { stop() } } } }"

def creation : YulContract := yul_creation% creationText

theorem creation_read : readCreation creationText = .ok creation := by kernel_rfl

example : creation.dispatcher = .Block
    [ .Let ["n"] (some (.Call (.inl .DATASIZE)
        [.Lit (.ofNat 0x435f6465706c6f79656400000000000000000000000000000000000000000000)]))
    , <s datacopy(0, dataoffset(0x435f6465706c6f79656400000000000000000000000000000000000000000000), n) >
    , <s return(0, n) > ] := rfl

/-- error: yul_runtime%: builtin 'datasize' reads the bytes of the code being run, which only creation code has -/
#guard_msgs in
example : YulContract := yul_runtime% "object \"C\" { code { } object \"D\" { code { { pop(datasize(\"D\")) } } } }"

end RatsolTest.Parser.Elab
