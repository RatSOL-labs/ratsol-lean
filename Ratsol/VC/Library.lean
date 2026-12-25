import Ratsol.VC.Omega
import Ratsol.Yul.MulDiv

/-!
# Calls of proved library functions in symbolic execution

Running the body of a function such as OpenZeppelin's `mulDiv` on symbolic words gives a word
expression that no arithmetic tactic reads as the number it is. `Ratsol/Yul/` proves once what a
call of such a function does, and symbolic execution uses that theorem in place of the body. This
module has what the functions share (`Ratsol.VC.MulDiv`, `Ratsol.VC.Sqrt`):

* A property `Has … c f` says that the contract `c` has the proved definition as its function `f`. The
  compiled code only proposes the names `f`: the kernel checks each against the contract's function
  table (`provedByTable`). `add_code_eqns` adds these facts as hypotheses.
* `rewriteCall` rewrites a call of a function with such a hypothesis to its result.

A function with another definition, whatever its name, gets no such fact, and its body is run like
any other.
-/

namespace Ratsol.VC

open Lean Meta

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

/-- The proposition `ty` with a proof `thm args rfl … rfl`, with `n` equations such as
    `c.functions.lookup f = some …` that hold by evaluation. The kernel checks them here. -/
def provedByTable (ty : Expr) (thm : Name) (args : Array Expr) (n : Nat) : MetaM (Expr × Expr) := do
  let mut pf := mkAppN (mkConst thm) args
  for _ in [:n] do
    let .forallE _ eq _ _ ← whnfR (← inferType pf) | throwError "provedByTable: not an equation"
    let some (_, lhs, _) := eq.eq? | throwError "provedByTable: not an equation"
    pf := mkApp pf (← mkEqRefl lhs)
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

/-- What `rewriteCall` gives the theorem about a function: the state `Ok shared store` and the code
    `co` the call runs with, the hypothesis `has`, the fuel and `50 ≤ fuel`, and a proof of
    `x.toNat = v` for each argument `x`. -/
structure CallParts where
  shared : Expr
  store : Expr
  co : Expr
  has : Expr
  fuel : Expr
  hfuel : Expr
  values : Array Expr

/-- At a call of a function `f` with a hypothesis `has … c f`, in the contract `c`, and with as many
    arguments as `arity` gives for that hypothesis: the right side of the equation `thm` gives, once
    the arguments and the state are simplified. `thm` returns a proof of `hcode → call … = …`, where
    `hcode` says that `c` is the code the call runs in. -/
def rewriteCall (has : Name) (arity : Expr → MetaM Nat) (thm : CallParts → MetaM Expr) (e : Expr) :
    SimpM Simp.Step := do
  let_expr EvmYul.Yul.call n args fopt co s := e | return .continue
  let_expr Option.some _ fE := fopt | return .continue
  let mut facts := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOf has && ty.appArg! == fE then facts := facts.push (d.toExpr, ← arity ty)
  if facts.isEmpty then return .continue
  let some fuel ← getNatValue? n | return .continue
  unless 50 ≤ fuel do return .continue
  let rArgs ← Simp.simp args
  let rs ← Simp.simp s
  let some (_, xs) := rArgs.expr.listLit? | return .continue
  let_expr EvmYul.Yul.State.Ok shared store := rs.expr | return .continue
  let hfuel ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit 50, n])
  let values ← xs.toArray.mapM fun x => return (← wordValue x).2
  for (h, arity) in facts do
    unless xs.length = arity do continue
    let pf ← thm { shared, store, co, has := h, fuel := n, hfuel, values }
    let .forallE _ hcode _ _ ← whnfR (← inferType pf) | continue
    let r ← Simp.simp hcode
    unless r.expr.isTrue do continue
    let pf := mkApp pf (← mkOfEqTrue (← r.getProof))
    let some (_, _, rhs) := (← inferType pf).eq? | continue
    let hArgs ← mkCongrArg (mkApp e.getAppFn n) (← rArgs.getProof)
    let hCall ← mkCongr (← mkCongrFun (← mkCongrFun hArgs fopt) co) (← rs.getProof)
    return .visit { expr := rhs, proof? := some (← mkEqTrans hCall pf) }
  return .continue

end Ratsol.VC
