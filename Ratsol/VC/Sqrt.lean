import Ratsol.VC.Library
import Ratsol.Yul.Sqrt

/-!
# Calls of `sqrt` in symbolic execution

`sqrtFacts` finds the functions of a contract that have the definition `Ratsol.Yul.Sqrt` covers, and
`sqrtCall`, a simproc of `vc_simp`, rewrites a call of one to its result, the word of `Nat.sqrt a`.
What that number is, `vc_omega` knows by the squares around it. How this works, and what is trusted,
is described in `Ratsol.VC.Library`.
-/

namespace Ratsol.VC

open Lean Meta Ratsol.Yul.Sqrt
open Ratsol.Yul.MulDiv (wrappingDivDef)
open EvmYul.Yul.Ast (YulContract)

/-- The functions of `c` among `names` that are a `sqrt` `Ratsol.Yul.Sqrt` covers, each with its
    division helper. -/
def sqrtForms (c : YulContract) (names : List String) : List (String × String) :=
  names.filterMap fun f => do
    let d ← c.functions.lookup f
    let h ← names.find? fun h =>
      d == sqrtDef h && c.functions.lookup h == some wrappingDivDef
    return (f, h)

private unsafe def evalSqrtFormsImpl (e : Expr) : MetaM (List (String × String)) :=
  evalExpr (List (String × String)) (toTypeExpr (List (String × String))) e

/-- The value of `e`, computed by the compiled code. -/
@[implemented_by evalSqrtFormsImpl]
private opaque evalSqrtForms (e : Expr) : MetaM (List (String × String))

/-- `HasSqrt c f` with its proof, for each function `f` of the contract constant `c` that has the
    definition `Ratsol.Yul.Sqrt` covers. `names` are the string literals of `c`'s function table.
    Nothing is evaluated for a table without the variable name `var_xn`. -/
def sqrtFacts (c : Expr) (names : List String) : MetaM (List (Expr × Expr)) := do
  unless names.contains "var_xn" do return []
  -- a contract that is not compiled cannot be evaluated: its calls are run
  let forms ← try evalSqrtForms (mkApp2 (mkConst ``sqrtForms) c (toExpr names))
    catch _ => return []
  forms.mapM fun (f, h) =>
    provedByTable (mkApp2 (mkConst ``HasSqrt) c (toExpr f)) ``HasSqrt.byCall
      #[c, toExpr f, toExpr h] 2

/-- A call of a function `f` with a hypothesis `HasSqrt c f`: its result, by `HasSqrt.call_eq`. -/
simproc_decl sqrtCall (EvmYul.Yul.call _ _ _ _ _) :=
  rewriteCall ``HasSqrt (fun _ => return 1) fun p =>
    let state : Array (Option Expr) := #[p.shared, p.store, p.co]
    mkAppOptM ``HasSqrt.call_eq (state ++ #[none, none, p.has, p.fuel, p.hfuel]
      ++ Array.replicate 2 none ++ p.values.map some)

end Ratsol.VC
