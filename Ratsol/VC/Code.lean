import Lean.Elab.Tactic
import EvmYul.Yul.Ast
import Ratsol.VC.MulDiv
import Ratsol.VC.Sqrt

/-!
# The contract's code as hypotheses

A goal about a call mentions the contract by name (`ownerCode`), and the interpreter reads its
dispatcher and function table through the projections `ownerCode.dispatcher` and
`ownerCode.functions`. `simp` cannot unfold such a projection of a constant by itself, and a simproc
on the projection does not fire. `add_code_eqns` instead adds, for each contract constant in the
goal, the equations `c.dispatcher = <its statements>` and `c.functions = <its function table>` as
hypotheses, proved by `rfl`; `simp` rewrites with them where the code is read, and the contract stays
folded everywhere else in the state. For each function of the contract with the
proved definition of `mulDiv` or `sqrt` it also adds that fact (`Ratsol.VC.Library`).

`clear_code_eqns` removes them again, before arithmetic that does not need the code.
-/

namespace Ratsol.VC

open Lean Meta Elab Tactic

/-- `c.dispatcher` or `c.functions` for a contract constant `c`, and what it is by definition. -/
def codeField? (e : Expr) : MetaM (Option Expr) := do
  let some n := e.getAppFn.constName? | return none
  unless e.getAppNumArgs == 1 do return none
  unless n == ``EvmYul.Yul.Ast.YulContract.dispatcher || n == ``EvmYul.Yul.Ast.YulContract.functions do
    return none
  let c := e.appArg!
  unless c.isConst do return none
  let some v ← unfoldDefinition? c | return none
  let_expr EvmYul.Yul.Ast.YulContract.mk d f := (← whnfR v) | return none
  return some (if n == ``EvmYul.Yul.Ast.YulContract.dispatcher then d else f)

/-- The constants of type `YulContract` with a definition that `e` mentions. -/
def codeConsts (e : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  for c in e.getUsedConstants do
    let info ← getConstInfo c
    if info.type.isConstOf ``EvmYul.Yul.Ast.YulContract && info.hasValue then
      out := out.push (mkConst c)
  return out

/-- Is `ty` a fact about the code that `add_code_eqns` adds: an equation `c.dispatcher = …` or
    `c.functions = …`, or `HasMulDiv x y d c f`, or `HasSqrt c f`? -/
def isCodeEqn (ty : Expr) : Bool :=
  match ty.eq? with
  | some (_, lhs, _) =>
    lhs.getAppNumArgs == 1 && (lhs.isAppOf ``EvmYul.Yul.Ast.YulContract.dispatcher
      || lhs.isAppOf ``EvmYul.Yul.Ast.YulContract.functions)
  | none => ty.isAppOf ``Ratsol.Yul.MulDiv.HasMulDiv || ty.isAppOf ``Ratsol.Yul.Sqrt.HasSqrt

/-- Adds `c.dispatcher = …` and `c.functions = …` for each contract constant `c` in the goal, and
    `HasMulDiv x y d c f` or `HasSqrt c f` for each of its functions `f` that is a proved `mulDiv` or
    `sqrt`. -/
def addCodeEqns (g : MVarId) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let mut g := g
  for c in ← codeConsts t do
    for fld in [``EvmYul.Yul.Ast.YulContract.dispatcher, ``EvmYul.Yul.Ast.YulContract.functions] do
      let lhs := mkApp (mkConst fld) c
      let some rhs ← codeField? lhs | continue
      let (_, g') ← (← g.assert (← mkFreshUserName `hcode) (← mkEq lhs rhs) (← mkEqRefl rhs)).intro1P
      g := g'
      if fld == ``EvmYul.Yul.Ast.YulContract.functions then
        let names := (stringLits rhs).toList
        for (ty, pf) in (← mulDivFacts c names) ++ (← sqrtFacts c names) do
          let (_, g') ← (← g.assert (← mkFreshUserName `hcode) ty pf).intro1P
          g := g'
  return g

/-- Adds the code equations of the contracts in the goal as hypotheses. -/
elab "add_code_eqns" : tactic => liftMetaTactic fun g => return [← addCodeEqns g]

/-- Removes the code equations from the context. -/
def clearCodeEqns (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for d in ← getLCtx do
    if !d.isImplementationDetail && isCodeEqn (← instantiateMVars d.type) then
      g ← g.tryClear d.fvarId
  return g

/-- Removes the code equations from the context. -/
elab "clear_code_eqns" : tactic => liftMetaTactic fun g => return [← clearCodeEqns g]

end Ratsol.VC
