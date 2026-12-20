import EvmYul.Yul.YulNotation

/-!
# Yul code that keeps its source text

`<yul { ... } >` and `<yulf function f(...) { ... } >` elaborate Yul exactly like EVMYulLean's
`<s ... >` and `<f ... >`, and also keep the source text they were written in. The differential
test compiles that text with `solc` and runs it on the EVM, so a mistake in the translation from
text to AST shows up as a difference, not only a mistake in the interpreter.
-/

namespace RatsolTest.Diff

open Lean Elab Term EvmYul.Yul.Ast EvmYul.Yul.Notation

/-- A piece of Yul: the source text as written and the AST it elaborates to. -/
structure YulSrc (α : Type) where
  text : String
  ast : α

/-- A Yul function definition with its name, as written and as an AST. -/
structure YulFun where
  name : String
  text : String
  ast : FunctionDefinition

private def sourceText (stx : Syntax) : TermElabM String := do
  let some text := stx.reprint | throwError "cannot recover the source text of this Yul code"
  return text.trimAscii.toString

elab "<yul" s:stmt ">" : term => do
  let text ← sourceText s.raw
  let ast ← translateStmt s
  elabTerm (← `(YulSrc.mk (α := Stmt) $(Syntax.mkStrLit text) $ast)) none

elab "<yulf" f:function_definition ">" : term => do
  let text ← sourceText f.raw
  let name := f.raw[1].getId.toString
  let ast ← translateFdef f
  elabTerm (← `(YulFun.mk $(Syntax.mkStrLit name) $(Syntax.mkStrLit text) $ast)) none

end RatsolTest.Diff
