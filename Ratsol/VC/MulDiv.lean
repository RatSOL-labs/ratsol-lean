import Ratsol.VC.Omega
import Ratsol.Yul.MulDiv

/-!
# Calls of `mulDiv` in symbolic execution

Running the body of OpenZeppelin's `mulDiv` on symbolic words gives a word expression that no
arithmetic tactic reads as a quotient. `Ratsol.Yul.MulDiv` proves once what a call of it does, and
symbolic execution uses that theorem in place of the body:

* `mulDivFacts c` finds the functions of a contract `c` that have the proved definition and gives
  `HasMulDiv c f` for each. The compiled code only proposes them: the kernel checks each against
  the contract's function table. `add_code_eqns` adds them as hypotheses.
* `mulDivCall`, a simproc of `vc_simp`, rewrites a call of such a function to its result: two
  `if`s, on the divisor and on the size of the quotient, that `vc_loop` splits on.

A function with another definition, whatever its name, gets no such fact, and its body is run like
any other.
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

/-- The string literals in `e`, each once. -/
def stringLits (e : Expr) : Array String :=
  let (_, _, out) := (go e).run ({}, {}, #[]) |>.2
  out
where
  go (e : Expr) : StateM (Std.HashSet Expr × Std.HashSet String × Array String) Unit := do
    let (seen, strs, out) ← get
    if seen.contains e then return
    set (seen.insert e, strs, out)
    match e with
    | .lit (.strVal s) =>
      modify fun (seen, strs, out) =>
        if strs.contains s then (seen, strs, out) else (seen, strs.insert s, out.push s)
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => pure ()

/-- `HasMulDiv c f` with its proof, for each function `f` of the contract constant `c`, whose
    function table is `table`, that has a definition `Ratsol.Yul.MulDiv` covers. The kernel checks
    each proof here. Nothing is evaluated for a table without the parameter name
    `var_denominator`. -/
def mulDivFacts (c table : Expr) : MetaM (List (Expr × Expr)) := do
  let names := (stringLits table).toList
  unless names.contains "var_denominator" do return []
  -- a contract that is not compiled cannot be evaluated: its calls are run
  let forms ← try evalMulDivForms (mkApp2 (mkConst ``mulDivForms) c (toExpr names))
    catch _ => return []
  forms.mapM fun (f, helper) => do
    let ty := mkApp2 (mkConst ``HasMulDiv) c (toExpr f)
    -- `c.functions.lookup f = some …`, by evaluation in the kernel
    let byRfl (thm : Name) (args : Array Expr) (n : Nat) : MetaM Expr := do
      let mut pf := mkAppN (mkConst thm) args
      for _ in [:n] do
        let .forallE _ eq _ _ ← whnfR (← inferType pf) | throwError "mulDivFacts: not an equation"
        let some (_, lhs, _) := eq.eq? | throwError "mulDivFacts: not an equation"
        pf := mkApp pf (← mkEqRefl lhs)
      return pf
    let pf ← match helper with
      | none => byRfl ``HasMulDiv.inline #[c, toExpr f] 1
      | some h => byRfl ``HasMulDiv.byCall #[c, toExpr f, toExpr h] 2
    return (ty, mkConst (← mkAuxLemma [] ty pf))

/-- The value of the word `x`, with a proof of `x.toNat = v`: `x.toNat` simplified, and `v % 2 ^ 256`
    as `v` when the context bounds `v`, as after a checked addition. Otherwise the remainder would
    stay inside a product, where arithmetic does not see it. -/
def wordValue (x : Expr) : SimpM (Expr × Expr) := do
  let r ← Simp.simp (mkApp (mkConst ``EvmYul.UInt256.toNat) x)
  let pf ← r.getProof
  if let (``HMod.hMod, #[.const ``Nat _, _, _, _, v, m]) := r.expr.getAppFnArgs then
    if let some hlt ← proveByOmega? (← mkAppM ``LT.lt #[v, m]) then
      return (v, ← mkEqTrans pf (← mkAppM ``Nat.mod_eq_of_lt #[hlt]))
  return (r.expr, pf)

/-- At a call of a function `f` with a hypothesis `HasMulDiv c f`, in the contract `c`: its result
    by `HasMulDiv.call_eq`, once the arguments and the state are simplified. -/
simproc_decl mulDivCall (EvmYul.Yul.call _ _ _ _ _) := fun e => do
  let_expr EvmYul.Yul.call n args fopt co s := e | return .continue
  let_expr Option.some _ fE := fopt | return .continue
  let mut facts := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let (``HasMulDiv, #[_, f]) := (← instantiateMVars d.type).getAppFnArgs then
      if f == fE then facts := facts.push d.toExpr
  if facts.isEmpty then return .continue
  let some fuel ← getNatValue? n | return .continue
  unless 50 ≤ fuel do return .continue
  let rArgs ← Simp.simp args
  let rs ← Simp.simp s
  let some (_, [x, y, d]) := rArgs.expr.listLit? | return .continue
  let_expr EvmYul.Yul.State.Ok shared store := rs.expr | return .continue
  let hn ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit 50, n])
  let (_, ha) ← wordValue x
  let (_, hb) ← wordValue y
  let (_, hd) ← wordValue d
  for h in facts do
    let pf ← mkAppOptM ``HasMulDiv.call_eq
      #[shared, store, co, none, none, h, n, hn, none, none, none, none, none, none, ha, hb, hd]
    let .forallE _ hcode _ _ ← whnfR (← inferType pf) | continue
    let r ← Simp.simp hcode
    unless r.expr.isTrue do continue
    let pf := mkApp pf (← mkOfEqTrue (← r.getProof))
    let some (_, _, rhs) := (← inferType pf).eq? | continue
    let f := e.getAppFn
    let hArgs ← mkCongrArg (mkApp f n) (← rArgs.getProof)
    let hCall ← mkCongr (← mkCongrFun (← mkCongrFun hArgs fopt) co) (← rs.getProof)
    return .visit { expr := rhs, proof? := some (← mkEqTrans hCall pf) }
  return .continue

end Ratsol.VC
