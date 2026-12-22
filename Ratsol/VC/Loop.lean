import Ratsol.VC.Code
import Ratsol.VC.Step

/-!
# `vc_loop`: execute, split, close

`vc_loop` proves a goal about a call by alternating `vc_simp` steps and case splits:

1. Run `vc_simp`, with the propositions of the local context (the code equations, the hypotheses of
   the statement and the conditions of the splits so far) as rewrite rules. It executes until the
   call ends or an `if` whose condition it cannot decide.
2. If the goal still has such an `if` on condition `c`, try to decide `c` from the context with
   `vc_leaf`: if `c` or `¬c` follows, add it as a hypothesis and go on with one goal. Otherwise split
   the goal on `c` and go on with each case.
3. When no `if` is left, close the goal with `vc_leaf`: arithmetic with `vc_omega`, after the bitwise
   and word lemmas. A returned value that the statement asks for (`∃ res < bound, the call returns
   res ∧ …`) is the word the call returned (`exists_returned_word`).

A path has at most 40 steps (a decided condition or a split each). Goals that `vc_loop` cannot close are left open, so the
proof fails with them as unsolved goals.
-/

namespace Ratsol.VC

open Lean Meta Elab Tactic

/-- The discharger of `vc_leaf`'s rewrites. -/
syntax "vc_disch" : tactic
macro_rules | `(tactic| vc_disch) => `(tactic| first | decide | vc_omega | simp)

/-- Puts the condition of a split into the form `vc_simp` uses for it. -/
syntax "vc_norm_hyp " ident : tactic
macro_rules | `(tactic| vc_norm_hyp $h) => `(tactic|
  simp (config := { implicitDefEqProofs := false }) only [Ratsol.UInt256.mk_ofNat, Ratsol.UInt256.ofNat_eq_ofNat, ne_eq, Nat.reduceMod,
    Nat.reducePow, Nat.zero_mod, Ratsol.VC.slotWord_mod, Ratsol.VC.addr_val_mod,
    Ratsol.UInt256.toNat_ofNat] at $h:ident)

/-- The return part of a statement: some `res` below `B` is the returned word `v`, and `Q res`
    holds. The only candidate is `v` itself, so the existential goes away. -/
theorem exists_returned_word (v : EvmYul.UInt256) (B : Nat) (hB : B ≤ 2 ^ 256) (Q : Nat → Prop) :
    (∃ res, res < B ∧ v.toByteArray = (EvmYul.UInt256.ofNat res).toByteArray ∧ Q res)
      ↔ v.toNat < B ∧ Q v.toNat := by
  constructor
  · rintro ⟨res, hr, he, hq⟩
    obtain rfl := Ratsol.Yul.toByteArray_inj.1 he
    rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hr, hq⟩
  · rintro ⟨hr, hq⟩
    exact ⟨v.toNat, hr, by rw [Ratsol.UInt256.ofNat_toNat], hq⟩

/-- Closes a goal with no execution left: the goal is already closed, or follows by arithmetic once
    words are numbers and masks are arithmetic. Like `vc_simp`, its rewrites keep a proof step for
    `rfl` lemmas such as `toNat_ofNat`, so the kernel does not have to unfold arithmetic. -/
syntax "vc_leaf" : tactic
macro_rules | `(tactic| vc_leaf) => `(tactic| first
  | done
  | (clear_code_eqns
     simp (config := { implicitDefEqProofs := false }) (disch := vc_disch) only
       [Ratsol.VC.exists_returned_word,
       Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt, Ratsol.VC.orSep,
       Ratsol.VC.andMask, Nat.reducePow, Nat.reduceMul, Nat.pow_zero, Nat.div_one, Nat.mul_zero,
       Nat.mul_one, Nat.zero_mul, Ratsol.UInt256.ofNat_eq_ofNat, Option.some.injEq, exists_eq_left',
       exists_eq_left, Option.some_inj, Ratsol.Spec.slotWord_empty, Nat.shiftRight_eq_div_pow,
       Nat.shiftLeft_eq, Nat.mod_mod_of_dvd] at * <;> vc_omega)
  | (clear_code_eqns; vc_omega))

/-- The propositions of the local context to rewrite with: all, except equations whose right side
    contains their left side (they would loop). They are passed by name, so a hypothesis shadowed by
    a later one of the same name is not used. -/
def simpHyps : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    if let some (_, l, r) := (← instantiateMVars d.type).eq? then
      if (r.find? (· == l)).isSome then continue
    out := out.push d.toExpr
  return out

/-- `vc_simp` with the propositions of the local context. -/
def runVcSimp : TacticM Unit := withMainContext do
  let mut args : Array Syntax := #[]
  for h in ← simpHyps do
    args := args.push (← `(Lean.Parser.Tactic.simpLemma| $(mkIdent (← h.fvarId!.getUserName)):term)).raw
  let sep : Syntax.TSepArray [``Lean.Parser.Tactic.simpStar, ``Lean.Parser.Tactic.simpErase,
    ``Lean.Parser.Tactic.simpLemma] "," := Syntax.TSepArray.ofElems (args.map (⟨·⟩))
  evalTactic (← `(tactic| vc_simp [$sep,*]))

/-- The condition of the first `if` in `e` that does not depend on a bound variable. -/
partial def findIteCond (e : Expr) : Option Expr :=
  if e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars then some (e.getArg! 1)
  else match e with
    | .app f a => (findIteCond f).orElse fun _ => findIteCond a
    | .lam _ t b _ | .forallE _ t b _ => (findIteCond t).orElse fun _ => findIteCond b
    | .letE _ t v b _ => ((findIteCond t).orElse fun _ => findIteCond v).orElse fun _ => findIteCond b
    | .mdata _ b | .proj _ _ b => findIteCond b
    | _ => none

/-- A proof of `p` by `vc_leaf` in the context of the main goal, or `none`. -/
def proveByLeaf? (p : Expr) : TacticM (Option Expr) := do
  let m ← mkFreshExprSyntheticOpaqueMVar p
  let s ← saveState
  let gs ← getGoals
  try
    setGoals [m.mvarId!]
    evalTactic (← `(tactic| vc_leaf))
    unless (← getGoals).isEmpty do throwError "vc_leaf left goals"
    setGoals gs
    return some (← instantiateMVars m)
  catch _ =>
    s.restore
    return none

/-- The loop of `vc_loop` on the main goal, with at most `fuel` more splits along each path.
    `counter` numbers the hypotheses that the splits add (`vc_0`, `vc_1`, …). -/
partial def splitLoop (fuel : Nat) (counter : IO.Ref Nat) : TacticM Unit := do
  if fuel = 0 then return
  -- no progress is not an error: the goal may already have no execution left
  try runVcSimp catch e =>
    unless (← e.toMessageData.toString) == "`simp` made no progress" do throw e
  if (← getGoals).isEmpty then return
  let g ← getMainGoal
  match findIteCond (← instantiateMVars (← g.getType)) with
  | none => try evalTactic (← `(tactic| vc_leaf)) catch _ => pure ()
  | some c =>
    let name := Name.mkSimple s!"vc_{← counter.modifyGet fun i => (i, i + 1)}"
    -- decided by the context?
    for p in [c, mkNot c] do
      if let some pf ← g.withContext (proveByLeaf? p) then
        let (_, g') ← (← g.assert name p pf).intro1P
        setGoals [g']
        splitLoop (fuel - 1) counter
        return
    let (a, b) ← g.byCases c name
    let mut rest := []
    for g in [a.mvarId, b.mvarId] do
      setGoals [g]
      try evalTactic (← `(tactic| vc_norm_hyp $(mkIdent name))) catch _ => pure ()
      if (← getGoals).isEmpty then continue
      splitLoop (fuel - 1) counter
      rest := rest ++ (← getGoals)
    setGoals rest

/-- Proves the main goal by symbolic execution: `vc_simp` steps, a split at each `if` that the
    context does not decide, and `vc_leaf` at the end of each path. Leaves what it cannot close. -/
elab "vc_loop" : tactic => focus do
  splitLoop 40 (← IO.mkRef 0)

end Ratsol.VC
