import Ratsol.VC.Library

/-!
# Calls of `mulDiv` in symbolic execution

`mulDivFacts` finds the functions of a contract that have the definition `Ratsol.Yul.MulDiv` covers,
and `mulDivCall`, a simproc of `vc_simp`, rewrites a call of one to its result: two `if`s, on the
divisor and on the size of the quotient, that `vc_loop` splits on. How this works, and what is
trusted, is described in `Ratsol.VC.Library`.
-/

namespace Ratsol.VC

open Lean Meta Ratsol.Yul.MulDiv
open EvmYul.Yul.Ast (YulContract)

/-- How the function `f` of `c` is a `mulDiv` that `Ratsol.Yul.MulDiv` covers, if it is: with the
    check for a zero divisor inlined (`some none`), or with the helper `h`, one of `names`
    (`some (some h)`). -/
def mulDivForm? (c : YulContract) (names : List String) (f : String) : Option (Option String) := do
  let d ← c.functions.lookup f
  if d == mulDivDef divideInline then return none
  some <$> names.find? fun h =>
    d == mulDivDef (divideByCall h) && c.functions.lookup h == some wrappingDivDef

/-- The functions of `c` among `names` that are a `mulDiv` `Ratsol.Yul.MulDiv` covers. -/
def mulDivForms (c : YulContract) (names : List String) : List (String × Option String) :=
  names.filterMap fun f => (mulDivForm? c names f).map (f, ·)

private unsafe def evalMulDivFormsImpl (e : Expr) : MetaM (List (String × Option String)) :=
  evalExpr (List (String × Option String)) (toTypeExpr (List (String × Option String))) e

/-- The value of `e`, computed by the compiled code. -/
@[implemented_by evalMulDivFormsImpl]
private opaque evalMulDivForms (e : Expr) : MetaM (List (String × Option String))

/-- `HasMulDiv c f` with its proof, for each function `f` of the contract constant `c` that has a
    definition `Ratsol.Yul.MulDiv` covers. `names` are the string literals of `c`'s function table.
    Nothing is evaluated for a table without the parameter name `var_denominator`. -/
def mulDivFacts (c : Expr) (names : List String) : MetaM (List (Expr × Expr)) := do
  unless names.contains "var_denominator" do return []
  -- a contract that is not compiled cannot be evaluated: its calls are run
  let forms ← try evalMulDivForms (mkApp2 (mkConst ``mulDivForms) c (toExpr names))
    catch _ => return []
  forms.mapM fun (f, helper) => do
    let ty := mkApp2 (mkConst ``HasMulDiv) c (toExpr f)
    match helper with
    | none => provedByTable ty ``HasMulDiv.inline #[c, toExpr f] 1
    | some h => provedByTable ty ``HasMulDiv.byCall #[c, toExpr f, toExpr h] 2

/-- A call of a function `f` with a hypothesis `HasMulDiv c f`: its result, by `HasMulDiv.call_eq`. -/
simproc_decl mulDivCall (EvmYul.Yul.call _ _ _ _ _) :=
  rewriteCall ``HasMulDiv (fun _ => return 3) fun p =>
    let state : Array (Option Expr) := #[p.shared, p.store, p.co]
    mkAppOptM ``HasMulDiv.call_eq (state ++ #[none, none, p.has, p.fuel, p.hfuel]
      ++ Array.replicate 6 none ++ p.values.map some)

end Ratsol.VC
