import EvmYul.Yul.YulNotation
import Ratsol.Yul.Names
import Ratsol.Yul.RoundTrip

/-!
# From the syntax tree to EVMYulLean's AST

`contract` turns a parsed code block into the `YulContract` that EVMYulLean's interpreter runs, and
`readRuntime` does the whole path from `solc`'s `irOptimized` text: parse, check the round trip,
pick the runtime object, lower its code. `readCreation` does the same for the creation code, the
code of the outer object, which a deployment runs.

What lowering does, and nothing more:
- Function definitions are taken out of the blocks they appear in and put in the contract's function
  table, in the order they are written (a function body cannot see the variables around it, so where
  it is defined does not matter). Names must be distinct and not name a builtin.
- If the code block holds exactly one statement and it is a block, that block is the dispatcher;
  `solc` wraps its code this way, and the semantics gives a block no scope of its own.
- A declaration and an assignment both become `Stmt.Let`, as in EVMYulLean (the interpreter treats
  them alike); a `switch` without `default` gets an empty one.
- Builtins are resolved with the table of EVMYulLean's own Yul notation
  (`EvmYul.Yul.Notation.parseFunction`). Any other called name must be a function defined in the
  code; builtins the semantics cannot run (`create`, `extcodehash`, ...) are rejected. Builtins
  that read the bytes or data objects of the code being run (`codesize`, `codecopy`, `datasize`,
  `dataoffset`, `datacopy`) are accepted in creation code only: a deployment gives the semantics
  those bytes, a call of runtime code does not.
- `setimmutable` is accepted in creation code only, and `loadimmutable` in runtime code only: that is
  where `solc` writes them. The name of the immutable is a string literal like any other; `solc`
  names it by the number of its declaration in the AST (`immutableWord`).
- `memoryguard(n)`, which `solc` uses to mark the start of free memory, becomes the literal `n`: it
  returns its argument.
- Literals become words: numbers by value (at most 2^256 - 1), `true` and `false` as 1 and 0,
  string and hex string literals as their bytes (at most 32), left-aligned.
- The argument of `datasize` and `dataoffset` must be the name of the object being read or of one
  nested in it, of any length; it becomes the word of that name (`objectWord`).
- The cases of a `switch` must have distinct values.
- A `for` loop must have an empty initializer (the AST has no place for one; `solc`'s optimizer
  moves initializers out of loops).

Anything else in the input is an error: there is no partial result. Not checked, as `solc`'s output
always gets them right: the number of arguments and return values of calls, and Yul's scoping (a
call is accepted if the function is defined anywhere in the code, a variable is not checked to be
declared).
-/

namespace Ratsol.Yul.Lower

open EvmYul EvmYul.Yul EvmYul.Yul.Ast
open Lexer (isDigit isHexDigit)

/-- Function definitions taken out of the code, with their names. -/
abbrev Fns := List (YulFunctionName × FunctionDefinition)

/-! ## Literals -/

/-- The value of a hex digit. -/
def hexDigit (b : UInt8) : Nat :=
  if b ≤ 57 then b.toNat - 48 else if b ≤ 70 then b.toNat - 55 else b.toNat - 87

def decValue (ds : List UInt8) : Nat := ds.foldl (fun n d => 10 * n + (d.toNat - 48)) 0

def hexValue (ds : List UInt8) : Nat := ds.foldl (fun n d => 16 * n + hexDigit d) 0

/-- The value of a number literal as written (the lexer only produces digits, or `0x` and hex
    digits). -/
def numberValue (t : String) : Nat :=
  match t.toByteArray.data.toList with
  | 48 :: 120 :: ds => hexValue ds
  | ds => decValue ds

/-- Bytes from pairs of hex digits. -/
def hexBytes : List UInt8 → List UInt8
  | a :: b :: rest => UInt8.ofNat (16 * hexDigit a + hexDigit b) :: hexBytes rest
  | _ => []

/-- The UTF-8 encoding of a code point below 2^16 (as in `\uNNNN`). -/
def utf8 (c : Nat) : List UInt8 :=
  if c < 0x80 then [UInt8.ofNat c]
  else if c < 0x800 then [UInt8.ofNat (0xC0 + c / 64), UInt8.ofNat (0x80 + c % 64)]
  else [UInt8.ofNat (0xE0 + c / 4096), UInt8.ofNat (0x80 + c / 64 % 64), UInt8.ofNat (0x80 + c % 64)]

/-- The bytes a string literal stands for: its contents with escapes decoded (`\\`, `\"`, `\'`,
    `\n`, `\r`, `\t`, `\xNN`, `\uNNNN`). -/
def unescape : List UInt8 → Except String (List UInt8)
  | [] => .ok []
  | 92 :: 120 :: a :: b :: rest =>
    if isHexDigit a && isHexDigit b then (hexBytes [a, b] ++ ·) <$> unescape rest
    else .error "invalid \\x escape in a string literal"
  | 92 :: 117 :: a :: b :: c :: d :: rest =>
    if isHexDigit a && isHexDigit b && isHexDigit c && isHexDigit d then
      (utf8 (hexValue [a, b, c, d]) ++ ·) <$> unescape rest
    else .error "invalid \\u escape in a string literal"
  | 92 :: b :: rest =>
    let decoded : Option UInt8 :=
      if b == 92 then some 92 else if b == 34 then some 34 else if b == 39 then some 39
      else if b == 110 then some 10 else if b == 114 then some 13 else if b == 116 then some 9
      else none
    match decoded with
    | some c => (c :: ·) <$> unescape rest
    | none => .error "unknown escape sequence in a string literal"
  | b :: rest => (b :: ·) <$> unescape rest

/-- At most 32 bytes as a word, left-aligned. -/
def leftAligned (bs : List UInt8) : Except String Nat :=
  if bs.length ≤ 32 then .ok (alignedWord bs)
  else .error "a string literal used as a value has more than 32 bytes"

/-- The word a literal stands for. -/
def literalValue : Cst.Literal → Except String Nat
  | .number t =>
    let n := numberValue t
    if n < 2 ^ 256 then .ok n else .error s!"number literal {t} does not fit in 256 bits"
  | .bool b => .ok (if b then 1 else 0)
  | .string t => do leftAligned (← unescape t.toByteArray.data.toList)
  | .hex t => leftAligned (hexBytes t.toByteArray.data.toList)

def literal (l : Cst.Literal) : Except String Ast.Literal := UInt256.ofNat <$> literalValue l

/-! ## Code -/

/-- Yul builtins of `solc`'s EVM dialect that the semantics cannot run: EVMYulLean's notation does
    not name them, or (`extcodecopy`, `extcodehash`) it names them but has no Yul meaning for them,
    and the interpreter would go on with a default state instead of failing. -/
def unsupportedBuiltins : List String :=
  ["pc", "difficulty", "clz", "create", "create2", "linkersymbol", "extcodecopy", "extcodehash"]

/-- Builtins that read the bytes or the data objects of the code being run. The semantics takes
    them from the execution environment, which a deployment fills with the creation bytecode and
    the constructor arguments; a call of runtime code is given neither, so they are accepted in
    creation code only. -/
def codeBuiltins : List String := ["codesize", "codecopy", "datasize", "dataoffset", "datacopy"]

/-- The first element that occurs twice, if any. -/
def firstDuplicate {α : Type} [DecidableEq α] : List α → Option α
  | [] => none
  | x :: xs => if x ∈ xs then some x else firstDuplicate xs

section
-- For creation code, which may use `codeBuiltins`, the names of the objects it can refer to; `none`
-- for runtime code.
variable (objects : Option (List String))

mutual
def expr : Cst.Expr → Except String Expr
  | .lit l => .Lit <$> literal l
  | .var n => .ok (.Var n)
  | .call f args =>
    if f = "memoryguard" then
      match args with
      | [.lit l] => .Lit <$> literal l
      | _ => .error "memoryguard needs exactly one literal argument"
    else if f ∈ unsupportedBuiltins || f.startsWith "verbatim" then
      .error s!"builtin '{f}' is not supported by the semantics"
    else if objects.isNone && f ∈ codeBuiltins then
      .error s!"builtin '{f}' reads the bytes of the code being run, which only creation code has"
    else if objects.isNone && f = "setimmutable" then
      .error "builtin 'setimmutable' sets an immutable of the code to deploy, which only creation code has"
    else if objects.isSome && f = "loadimmutable" then
      .error "builtin 'loadimmutable' reads an immutable of deployed code, and creation code has none"
    else if f = "datasize" || f = "dataoffset" then
      match args with
      | [.lit (.string name)] =>
        if name ∈ objects.getD [] then
          .ok (.Call (Notation.parseFunction f) [.Lit (.ofNat (objectWord name))])
        else .error s!"{f}(\"{name}\") names no object of the code"
      | _ => .error s!"{f} needs exactly one argument, the name of an object"
    else (.Call (Notation.parseFunction f) ·) <$> exprs args

def exprs : List Cst.Expr → Except String (List Expr)
  | [] => .ok []
  | e :: es => do return (← expr e) :: (← exprs es)
end

def exprStmt : Cst.Expr → Except String Stmt
  | e@(.call _ _) => .ExprStmtCall <$> expr objects e
  | _ => .error "an expression statement must be a call"

mutual
/-- A statement: what stays in the block (nothing for a function definition), and the function
    definitions in it. -/
def stmt : Cst.Stmt → Except String (List Stmt × Fns)
  | .block b => do
    let (b, fs) ← stmts b
    return ([.Block b], fs)
  | .funDef f ps rs b => do
    let (b, fs) ← stmts b
    return ([], (f, .Def ps rs b) :: fs)
  | .letDecl xs none => .ok ([.Let xs none], [])
  | .letDecl xs (some e) => do return ([.Let xs (some (← expr objects e))], [])
  | .assign xs e => do return ([.Let xs (some (← expr objects e))], [])
  | .ifStmt c b => do
    let c ← expr objects c
    let (b, fs) ← stmts b
    return ([.If c b], fs)
  | .switchStmt e cs d => do
    let e ← expr objects e
    let (cs, fs) ← cases cs
    if let some v := firstDuplicate (cs.map (·.1.toNat)) then
      .error s!"switch with two cases for the value {v}"
    let (d, gs) ← dflt d
    return ([.Switch e cs d], fs ++ gs)
  | .forLoop [] c p b => do
    let c ← expr objects c
    let (p, fs) ← stmts p
    let (b, gs) ← stmts b
    return ([.For c p b], fs ++ gs)
  | .forLoop _ _ _ _ => .error "a for loop with a non-empty initializer is not supported"
  | .breakStmt => .ok ([.Break], [])
  | .continueStmt => .ok ([.Continue], [])
  | .leaveStmt => .ok ([.Leave], [])
  | .exprStmt e => do return ([← exprStmt objects e], [])

def stmts : List Cst.Stmt → Except String (List Stmt × Fns)
  | [] => .ok ([], [])
  | s :: ss => do
    let (s, fs) ← stmt s
    let (ss, gs) ← stmts ss
    return (s ++ ss, fs ++ gs)

def cases : List (Cst.Literal × List Cst.Stmt) →
    Except String (List (Ast.Literal × List Stmt) × Fns)
  | [] => .ok ([], [])
  | (l, b) :: cs => do
    let l ← literal l
    let (b, fs) ← stmts b
    let (cs, gs) ← cases cs
    return ((l, b) :: cs, fs ++ gs)

def dflt : Option (List Cst.Stmt) → Except String (List Stmt × Fns)
  | none => .ok ([], [])
  | some b => stmts b
end

end

/-! ## Checks on the whole code -/

mutual
/-- Names of the non-builtin functions called in an expression. -/
def exprCalls : Expr → List String
  | .Call (.inr f) args => f :: exprsCalls args
  | .Call (.inl _) args => exprsCalls args
  | _ => []

def exprsCalls : List Expr → List String
  | [] => []
  | e :: es => exprCalls e ++ exprsCalls es
end

mutual
/-- Names of the non-builtin functions called in a statement. -/
def stmtCalls : Stmt → List String
  | .Block b => stmtsCalls b
  | .Let _ (some e) => exprCalls e
  | .Let _ none => []
  | .ExprStmtCall e => exprCalls e
  | .Switch e cs d => exprCalls e ++ casesCalls cs ++ stmtsCalls d
  | .For c p b => exprCalls c ++ stmtsCalls p ++ stmtsCalls b
  | .If c b => exprCalls c ++ stmtsCalls b
  | .Continue | .Break | .Leave => []

def stmtsCalls : List Stmt → List String
  | [] => []
  | s :: ss => stmtCalls s ++ stmtsCalls ss

def casesCalls : List (Ast.Literal × List Stmt) → List String
  | [] => []
  | (_, b) :: cs => stmtsCalls b ++ casesCalls cs
end

mutual
/-- The words of the names in the `setimmutable` statements of a statement. -/
def stmtImmutables : Stmt → List Nat
  | .ExprStmtCall (.Call (.inl .SETIMMUTABLE) [_, .Lit name, _]) => [name.toNat]
  | .Block b => stmtsImmutables b
  | .Switch _ cs d => casesImmutables cs ++ stmtsImmutables d
  | .For _ p b => stmtsImmutables p ++ stmtsImmutables b
  | .If _ b => stmtsImmutables b
  | .Let _ _ | .ExprStmtCall _ | .Continue | .Break | .Leave => []

def stmtsImmutables : List Stmt → List Nat
  | [] => []
  | s :: ss => stmtImmutables s ++ stmtsImmutables ss

def casesImmutables : List (Ast.Literal × List Stmt) → List Nat
  | [] => []
  | (_, b) :: cs => stmtsImmutables b ++ casesImmutables cs
end

/-- No immutable has two `setimmutable` statements. `solc` writes one for each, and assembles only the
    first of several: the semantics, where the last value counts, is right only for one. -/
def checkImmutables (body : List Stmt) (fns : Fns) : Except String Unit :=
  let set := stmtsImmutables body ++ (fns.map fun (_, f) => stmtsImmutables f.body).flatten
  if (firstDuplicate set).isSome then .error "an immutable is set by two setimmutable statements"
  else .ok ()

/-- Every called function is defined, and function names are distinct and are not builtins. -/
def check (body : List Stmt) (fns : Fns) : Except String Unit := do
  let names := fns.map (·.1)
  if let some f := firstDuplicate names then .error s!"function '{f}' is defined twice"
  if let some f := names.find? (fun f => (Notation.parseFunction f).isLeft || f = "memoryguard") then
    .error s!"function '{f}' has the name of a builtin"
  let calls := stmtsCalls body ++ (fns.map fun (_, f) => stmtsCalls f.body).flatten
  if let some f := calls.find? (· ∉ names) then .error s!"call of undefined function '{f}'"

/-- The dispatcher and the function definitions of a code block, in the order they are written;
    `objects` are the names creation code can refer to, and `none` for runtime code. -/
def code (objects : Option (List String)) (c : List Cst.Stmt) : Except String (Stmt × Fns) := do
  let (body, fns) ← stmts objects c
  check body fns
  if objects.isSome then checkImmutables body fns
  let dispatcher := match body with
    | [s@(.Block _)] => s
    | ss => .Block ss
  return (dispatcher, fns)

/-- The function table with the definitions `fns`, inserted in order. -/
def functionTable (fns : Fns) : Finmap (fun (_ : YulFunctionName) => FunctionDefinition) :=
  fns.foldl (fun m (f, d) => m.insert f d) ∅

/-- The contract for a code block: function definitions go to the function table, the rest is the
    dispatcher. -/
def contract (objects : Option (List String)) (c : List Cst.Stmt) : Except String YulContract := do
  let (dispatcher, fns) ← code objects c
  return { dispatcher, functions := functionTable fns }

end Lower

/-- The single object nested in `o`: for `solc`'s output, the runtime (`_deployed`) object. -/
def Cst.Object.deployed (o : Cst.Object) : Except String Cst.Object :=
  match o.children with
  | [r] => .ok r
  | rs => .error s!"expected one nested (runtime) object in object \"{o.name}\", found {rs.length}"

/-- The names the code of `o` can refer to: its own and those of the objects directly in it. -/
def Cst.Object.objectNames (o : Cst.Object) : List String := o.name :: o.children.map (·.name)

/-- A Yul code block as a contract (see `Lower.contract`), as runtime code. -/
def readContract (text : String) : Except String EvmYul.Yul.Ast.YulContract := do
  Lower.contract none (← readBlock text)

/-- The dispatcher and the function definitions of the runtime code in `solc`'s `irOptimized`
    output (see `Lower.code`). -/
def readRuntimeCode (text : String) : Except String (EvmYul.Yul.Ast.Stmt × Lower.Fns) := do
  Lower.code none (← (← readObject text).deployed).code

/-- The runtime code of a contract, from `solc`'s `irOptimized` output. -/
def readRuntime (text : String) : Except String EvmYul.Yul.Ast.YulContract := do
  Lower.contract none (← (← readObject text).deployed).code

/-- The dispatcher and the function definitions of the creation code in `solc`'s `irOptimized`
    output: the code of the outer object (see `Lower.code`). -/
def readCreationCode (text : String) : Except String (EvmYul.Yul.Ast.Stmt × Lower.Fns) := do
  let o ← readObject text
  Lower.code (some o.objectNames) o.code

/-- The creation code of a contract, from `solc`'s `irOptimized` output: the code of the outer
    object, which runs the constructor and returns the runtime code. -/
def readCreation (text : String) : Except String EvmYul.Yul.Ast.YulContract := do
  let o ← readObject text
  Lower.contract (some o.objectNames) o.code

end Ratsol.Yul
