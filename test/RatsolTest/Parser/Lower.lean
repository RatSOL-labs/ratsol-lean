import Ratsol.Yul.Lower
import Ratsol.Tactic.KernelRfl

/-!
# Lowering tests

The ASTs on the right are written with EVMYulLean's own notation (`<s ... >`, `<f ... >`), so these
tests compare the two translations from text to AST. Equalities of ASTs are checked by the kernel
(`kernel_rfl`), error messages by `decide`.
-/

namespace RatsolTest.Parser.Lower

open EvmYul.Yul.Ast EvmYul.Yul.Notation Ratsol.Yul

/-- The dispatcher of a code block, or the error. -/
def dispatcherOf (text : String) : Except String Stmt := (·.dispatcher) <$> readContract text

/-- The error message, if any. -/
def errorOf {α : Type} : Except String α → Option String
  | .ok _ => none
  | .error e => some e

-- `solc`'s extra block around the code is the dispatcher; `memoryguard(n)` is `n`.
example : dispatcherOf "{ { let _1 := memoryguard(128) mstore(64, _1) } }" =
    .ok <s { let _1 := 128 mstore(64, _1) } > := by kernel_rfl

-- A declaration and an assignment are both `Let`; a missing `default` is an empty one; literals are
-- words, whatever their spelling.
example : dispatcherOf "{ let x := 0x20 x := add(x, 32) switch x case 0x40 { leave } }" =
    .ok <s { let x := 32 x := add(x, 0x20) switch x case 64 { leave } default { } } > := by kernel_rfl

example : dispatcherOf "{ for { } lt(i, 3) { i := add(i, 1) } { if eq(i, 1) { continue } break } }" =
    .ok <s { for { } lt(i, 3) { i := add(i, 1) } { if eq(i, 1) { continue } break } } > := by
  kernel_rfl

-- Function definitions go to the function table, wherever they are written.
example : dispatcherOf "{ { sstore(0, f(1)) } function f(x) -> r { r := g(x) function g(y) -> s { s := y } } }" =
    .ok <s { sstore(0, f(1)) } > := by kernel_rfl

example : ((·.functions.lookup "f") <$> readContract
      "{ { sstore(0, f(1)) } function f(x) -> r { r := g(x) function g(y) -> s { s := y } } }") =
    .ok (some <f function f(x) -> r { r := g(x) } >) := by kernel_rfl

example : ((·.functions.lookup "g") <$> readContract
      "{ { sstore(0, f(1)) } function f(x) -> r { r := g(x) function g(y) -> s { s := y } } }") =
    .ok (some <f function g(y) -> s { s := y } >) := by kernel_rfl

-- A code block that is not a single block is the dispatcher as a whole.
example : dispatcherOf "{ sstore(0, 1) stop() }" = .ok <s { sstore(0, 1) stop() } > := by kernel_rfl

/-! Literal values. -/

example : Lower.literalValue (.number "0x20") = .ok 32 := by decide
example : Lower.literalValue (.number "007") = .ok 7 := by decide
example : Lower.literalValue (.bool true) = .ok 1 := by decide
example : Lower.literalValue (.bool false) = .ok 0 := by decide
example : Lower.literalValue (.number "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff") =
    .ok (2 ^ 256 - 1) := by decide
example : errorOf (Lower.literalValue (.number
      "0x10000000000000000000000000000000000000000000000000000000000000000")) =
    some "number literal 0x10000000000000000000000000000000000000000000000000000000000000000 does not fit in 256 bits" := by
  decide
-- Strings and hex strings are their bytes, left-aligned in the word.
example : Lower.literalValue (.string "ab") = .ok (0x6162 * 2 ^ 240) := by decide
example : Lower.literalValue (.string "\\x41\\n\\\\\\\"\\u00e9") = .ok (0x410a5c22c3a9 * 2 ^ 208) := by decide
example : Lower.literalValue (.hex "00ff") = .ok (0x00ff * 2 ^ 240) := by decide
example : Lower.literalValue (.string "") = .ok 0 := by decide
example : errorOf (Lower.literalValue (.string "012345678901234567890123456789012")) =
    some "a string literal used as a value has more than 32 bytes" := by decide
example : errorOf (Lower.literalValue (.string "\\x4g")) =
    some "invalid \\x escape in a string literal" := by decide
example : errorOf (Lower.literalValue (.string "\\u00g9")) =
    some "invalid \\u escape in a string literal" := by decide
example : errorOf (Lower.literalValue (.string "\\q")) =
    some "unknown escape sequence in a string literal" := by decide

/-! Errors: the whole input fails. -/

example : errorOf (readContract "{ pop(f()) }") = some "call of undefined function 'f'" := by decide
example : errorOf (readContract "{ pop(clz(1)) }") =
    some "builtin 'clz' is not supported by the semantics" := by decide
example : errorOf (readContract "{ pop(extcodehash(1)) }") =
    some "builtin 'extcodehash' is not supported by the semantics" := by decide
example : errorOf (readContract "{ extcodecopy(1, 0, 0, 32) }") =
    some "builtin 'extcodecopy' is not supported by the semantics" := by decide
example : errorOf (readContract "{ verbatim_0i_0o(hex\"00\") }") =
    some "builtin 'verbatim_0i_0o' is not supported by the semantics" := by decide +kernel
example : errorOf (readContract "{ function f() { } { function f() { } } }") =
    some "function 'f' is defined twice" := by decide
example : errorOf (readContract "{ function add(a, b) -> c { } }") =
    some "function 'add' has the name of a builtin" := by decide
example : errorOf (readContract "{ let x := memoryguard(y) }") =
    some "memoryguard needs exactly one literal argument" := by decide
example : errorOf (readContract "{ for { let i := 0 } lt(i, 3) { } { } }") =
    some "a for loop with a non-empty initializer is not supported" := by decide
example : errorOf (readContract "{ switch x case 1 { } case 0x01 { } }") =
    some "switch with two cases for the value 1" := by decide
-- Parse and round-trip errors come first.
example : errorOf (readContract "{ let x := }") =
    some "line 1, column 12: expected an expression, found '}'" := by decide

-- `readRuntime` takes the single object nested in the outer one.
example : errorOf (readRuntime "object \"C\" { code { } }") =
    some "expected one nested (runtime) object in object \"C\", found 0" := by decide
example : (·.dispatcher) <$> readRuntime
      "object \"C\" { code { } object \"C_deployed\" { code { { stop() } } } }" =
    .ok <s { stop() } > := by kernel_rfl

-- `readCreation` takes the outer object's code. Builtins that read the code's own bytes are
-- accepted there, and only there.
def creationText : String :=
  "object \"C\" { code { { let n := datasize(\"C_deployed\") \
    datacopy(0, dataoffset(\"C_deployed\"), n) \
    codecopy(n, datasize(\"C\"), sub(codesize(), datasize(\"C\"))) return(0, n) } } \
    object \"C_deployed\" { code { { stop() } } } }"

example : (·.dispatcher) <$> readCreation creationText =
    let c : Expr := .Lit (.ofNat (0x43 * 2 ^ 248))
    let d : Expr := .Lit (.ofNat (0x435f6465706c6f796564 * 2 ^ 176))
    .ok (.Block
      [ .Let ["n"] (some (.Call (.inl .DATASIZE) [d]))
      , .ExprStmtCall (.Call (.inl .DATACOPY) [.Lit (.ofNat 0), .Call (.inl .DATAOFFSET) [d], .Var "n"])
      , .ExprStmtCall (.Call (.inl .CODECOPY)
          [.Var "n", .Call (.inl .DATASIZE) [c],
            .Call (.inl .SUB) [.Call (.inl .CODESIZE) [], .Call (.inl .DATASIZE) [c]]])
      , .ExprStmtCall (.Call (.inl .RETURN) [.Lit (.ofNat 0), .Var "n"]) ]) := by kernel_rfl

example : (·.dispatcher) <$> readRuntime creationText = .ok <s { stop() } > := by kernel_rfl

example : errorOf (readRuntime
      "object \"C\" { code { } object \"C_deployed\" { code { { pop(codesize()) } } } }") =
    some "builtin 'codesize' reads the bytes of the code being run, which only creation code has" := by
  decide +kernel
example : errorOf (readContract "{ datacopy(0, 0, 32) }") =
    some "builtin 'datacopy' reads the bytes of the code being run, which only creation code has" := by
  decide +kernel

-- An immutable is named by a string literal. Creation code sets it, runtime code reads it, and
-- neither does the other.
example : (·.dispatcher) <$> readCreation
      "object \"C\" { code { { setimmutable(128, \"7\", 42) } } object \"C_deployed\" { code { } } }" =
    .ok <s { setimmutable(128, 0x3700000000000000000000000000000000000000000000000000000000000000, 42) } > := by
  kernel_rfl
example : (·.dispatcher) <$> readContract "{ { pop(loadimmutable(\"12\")) } }" =
    .ok <s { pop(loadimmutable(0x3132000000000000000000000000000000000000000000000000000000000000)) } > := by
  kernel_rfl
example : Lower.immutableWord 12 = 0x3132 * 2 ^ 240 := by decide +kernel
-- `solc` assembles only the first of two for one name, in whatever function they are.
example : errorOf (readCreation "object \"C\" { code { { setimmutable(0, \"7\", 1) f() }
      function f() { if caller() { setimmutable(0, \"7\", 2) } } } object \"C_deployed\" { code { } } }") =
    some "an immutable is set by two setimmutable statements" := by
  decide +kernel
example : (readCreation "object \"C\" { code { { setimmutable(0, \"7\", 1) setimmutable(0, \"8\", 1) } }
      object \"C_deployed\" { code { } } }").toOption.isSome = true := by
  decide +kernel
example : errorOf (readContract "{ setimmutable(0, \"7\", 1) }") =
    some "builtin 'setimmutable' sets an immutable of the code to deploy, which only creation code has" := by
  decide +kernel
example : errorOf (readCreation
      "object \"C\" { code { { pop(loadimmutable(\"7\")) } } object \"C_deployed\" { code { } } }") =
    some "builtin 'loadimmutable' reads an immutable of deployed code, and creation code has none" := by
  decide +kernel

/-- Creation code of the contract `CappedCounterWithLimit` that evaluates `e`. -/
def longNameText (e : String) : String :=
  "object \"CappedCounterWithLimit_35\" { code { { pop(" ++ e ++ ") } } \
    object \"CappedCounterWithLimit_35_deployed\" { code { { stop() } } } }"

-- The name of an object can have more than 32 bytes: it stands for the word of the last 32.
example : (·.dispatcher) <$> readCreation
      (longNameText "dataoffset(\"CappedCounterWithLimit_35_deployed\")") =
    .ok <s { pop(dataoffset(0x70706564436f756e746572576974684c696d69745f33355f6465706c6f796564)) } > := by
  kernel_rfl

-- A name that ends like an object's names no object, and neither does a value.
example : errorOf (readCreation
      (longNameText "datasize(\"UncappedCounterWithLimit_35_deployed\")")) =
    some "datasize(\"UncappedCounterWithLimit_35_deployed\") names no object of the code" := by
  decide +kernel
example : errorOf (readCreation (longNameText "datasize(0)")) =
    some "datasize needs exactly one argument, the name of an object" := by decide +kernel

-- Anywhere else a string literal has at most 32 bytes, an object's name too.
example : errorOf (readCreation (longNameText "\"CappedCounterWithLimit_35_deployed\"")) =
    some "a string literal used as a value has more than 32 bytes" := by decide +kernel
example : errorOf (readCreation (longNameText "mload(\"CappedCounterWithLimit_35_deployed\")")) =
    some "a string literal used as a value has more than 32 bytes" := by decide +kernel

end RatsolTest.Parser.Lower
