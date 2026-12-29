import Ratsol.Ghost.Storage
import Ratsol.VC.Omega

/-!
# `vc_sum_facts`: sums over a mapping after the call's writes

An invariant such as `sum(balances) == totalSupply` reads, after the call, the sum of a mapping over
the storage the call left: `mappingSum (slotWord acc.storage) p`, where `acc` is the account after
the call's `sstore`s, `(…(acc₀.updateStorage k₁ v₁)…).updateStorage kₙ vₙ`. No proof unfolds such a
sum, over `2 ^ 160` addresses; instead, `vc_sum_facts` relates it to the sum before each write, under
the collision freedom hypothesis `hinj : MappingSlotsInjective n` of the context
(`Ratsol/Ghost/Storage.lean`):

- a write of `v` to `m[x]`, for the mapping `m` at slot `p` and an address `x`:
  `sum after = sum before - m[x] before + v`, as integers (`mappingSum_updateStorage_entry`);
- a write to an entry of a mapping at another static slot `q`, or to a static slot `j`, with `q` and
  `j` below `n`: the sum is unchanged (`mappingSum_updateStorage_other`,
  `mappingSum_updateStorage_static`);
- a write to an entry `m'[a][b]` of a mapping inside a mapping, for which the context has a
  `NestedSlotApart n q a b`: the sum is unchanged (`mappingSum_updateStorage_nested`);
- a write to a slot after the first of a struct `m'[x]`, under `MemberSlotsInjective n w`: the sum is
  unchanged (`mappingSum_updateStorage_member`).

It adds these facts as hypotheses (`hsum_0`, `hsum_1`, …) for each sum in the goal, then for the sum
before the write, down to the storage before the call, and replaces each sum by a variable
everywhere (`sum_0`, …), so that the rewrites that follow cannot make two copies of the same sum
differ. A fact reads `m[x]` in the storage between two writes; `slotWord_updateStorage` turns that
read into an `if` on the slots, as for the other reads after a write. What is left is arithmetic for `vc_omega`, with the invariant before the call as a fact
about the sums over the storage before it. A write to a slot it does not know (a computed slot, or a
static slot it cannot show to be below `n`) gives no fact: the sums after it stay unrelated, and the
goal stays open.
-/

namespace Ratsol.VC

open Lean Meta Elab Tactic

/-- The sums over a mapping in `e`, `mappingSum w p` with no bound variable, each once. -/
def sumTerms (e : Expr) : MetaM (Array Expr) := do
  let found ← IO.mkRef (#[] : Array Expr)
  e.forEach fun t => do
    if t.isAppOfArity ``Ratsol.Ghost.mappingSum 2 && !t.hasLooseBVars then
      unless (← found.get).contains t do found.modify (·.push t)
  found.get

/-- A natural number literal `k`, also as `UInt256.ofNat k`. -/
def natArg? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``EvmYul.UInt256.ofNat 1 then (e.getArg! 0).nat? else none

/-- A proof of `x < 2 ^ 160`, from the context, or `none`. -/
def addressBound? (x : Expr) : TacticM (Option Expr) := do
  let p ← mkAppM ``LT.lt #[x, mkNatLit (2 ^ 160)]
  let m ← mkFreshExprSyntheticOpaqueMVar p
  let s ← saveState
  let gs ← getGoals
  try
    setGoals [m.mvarId!]
    evalTactic (← `(tactic| first | assumption | exact Fin.isLt _ | vc_omega))
    unless (← getGoals).isEmpty do throwError "not closed"
    setGoals gs
    return some (← instantiateMVars m)
  catch _ =>
    s.restore
    return none

theorem apart_of_eq {n q a b a' b' : Nat} (ha : a' = a) (hb : b' = b)
    (h : Ratsol.Layout.NestedSlotApart n q a' b') : Ratsol.Layout.NestedSlotApart n q a b :=
  ha ▸ hb ▸ h

/-- `q`, `a` and `b` for the slot `mappingSlot (mappingSlot (ofNat q) (ofNat a)) (ofNat b)` of an entry
    of a mapping inside a mapping. -/
def nestedKeys? (k : Expr) : Option (Expr × Expr × Expr) := do
  let num (e : Expr) : Option Expr :=
    if e.isAppOfArity ``EvmYul.UInt256.ofNat 1 then some (e.getArg! 0) else none
  guard (k.isAppOfArity ``Ratsol.Layout.mappingSlot 2)
  let inner := k.getArg! 0
  guard (inner.isAppOfArity ``Ratsol.Layout.mappingSlot 2)
  return (← num (inner.getArg! 0), ← num (inner.getArg! 1), ← num (k.getArg! 1))

/-- The fact about the sum `s` over storage after one write, under `hinj : MappingSlotsInjective n`,
    if the write is one the lemmas cover. -/
def sumFact? (hinj nE : Expr) (n : Nat) (s : Expr) : TacticM (Option Expr) := do
  let_expr Ratsol.Ghost.mappingSum w pE := s | return none
  let some p := pE.nat? | return none
  let_expr Ratsol.Spec.slotWord st := w | return none
  -- `acc.storage` is `acc.toPersistentAccountState.storage`
  unless st.isAppOfArity ``EvmYul.PersistentAccountState.storage 2 do return none
  let ps := st.getArg! 1
  unless ps.isAppOfArity ``EvmYul.Account.toPersistentAccountState 2 do return none
  let a := ps.getArg! 1
  unless a.isAppOfArity ``EvmYul.Account.updateStorage 4 do return none
  let acc := a.getArg! 1
  let k := a.getArg! 2
  let v := a.getArg! 3
  unless p < n do return none
  let lt (iE : Expr) : MetaM Expr := do mkDecideProof (← mkAppM ``LT.lt #[iE, nE])
  if let some (qE, aE, bE) := nestedKeys? k then
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      let_expr Ratsol.Layout.NestedSlotApart n' q' a' b' := ty | continue
      unless n' == nE && q' == qE do continue
      -- the same keys, though the path may have replaced one by an equal one
      let some ha ← proveByOmega? (← mkEq a' aE) | continue
      let some hb ← proveByOmega? (← mkEq b' bE) | continue
      return some (← mkAppOptM ``Ratsol.Ghost.mappingSum_updateStorage_nested
        #[none, nE, pE, qE, aE, bE, hinj, ← lt pE, ← mkAppM ``apart_of_eq #[ha, hb, d.toExpr], acc, v])
    return none
  else if k.isAppOfArity ``Ratsol.Layout.memberSlot 3 then
    let qU := k.getArg! 0
    let xU := k.getArg! 1
    let iE := k.getArg! 2
    unless qU.isAppOfArity ``EvmYul.UInt256.ofNat 1 && xU.isAppOfArity ``EvmYul.UInt256.ofNat 1 do
      return none
    let qE := qU.getArg! 0
    let some q := qE.nat? | return none
    let some i := iE.nat? | return none
    unless q < n && i != 0 do return none
    let some d := (← getLCtx).findDecl? fun d =>
        if !d.isImplementationDetail && isMembersHyp d.type then some d else none
      | return none
    let wE := d.type.getArg! 1
    let some w := wE.nat? | return none
    unless i < w do return none
    let some hx ← addressBound? (xU.getArg! 0) | return none
    return some (← mkAppOptM ``Ratsol.Ghost.mappingSum_updateStorage_member
      #[none, nE, wE, pE, qE, xU.getArg! 0, iE, hinj, d.toExpr, ← lt pE, ← lt qE, hx,
        ← mkDecideProof (← mkAppM ``LT.lt #[iE, wE]),
        ← mkDecideProof (← mkAppM ``Ne #[iE, mkNatLit 0]), acc, v])
  else if k.isAppOfArity ``Ratsol.Layout.mappingSlot 2 then
    let qU := k.getArg! 0
    let xU := k.getArg! 1
    unless qU.isAppOfArity ``EvmYul.UInt256.ofNat 1 && xU.isAppOfArity ``EvmYul.UInt256.ofNat 1 do
      return none
    let qE := qU.getArg! 0
    let x := xU.getArg! 0
    let some q := qE.nat? | return none
    unless q < n do return none
    let some hx ← addressBound? x | return none
    if q == p then
      return some (← mkAppOptM ``Ratsol.Ghost.mappingSum_updateStorage_entry
        #[none, nE, pE, x, hinj, ← lt pE, hx, acc, v])
    else
      let hqp ← mkDecideProof (← mkAppM ``Ne #[qE, pE])
      return some (← mkAppOptM ``Ratsol.Ghost.mappingSum_updateStorage_other
        #[none, nE, pE, qE, x, hinj, ← lt pE, ← lt qE, hqp, hx, acc, v])
  else
    unless k.isAppOfArity ``EvmYul.UInt256.ofNat 1 do return none
    let jE := k.getArg! 0
    let some j := jE.nat? | return none
    unless j < n do return none
    return some (← mkAppOptM ``Ratsol.Ghost.mappingSum_updateStorage_static
      #[none, nE, pE, jE, hinj, ← lt pE, ← lt jE, acc, v])

/-- Adds the facts about the sums over a mapping in the goal, after each write of the call, and
    replaces each sum by a variable (see the module's documentation). Does nothing without a sum in
    the goal or a collision freedom hypothesis in the context. -/
elab "vc_sum_facts" : tactic => withMainContext do
  let g ← getMainGoal
  let some d := (← getLCtx).findDecl? fun d =>
      if !d.isImplementationDetail && isSlotsHyp d.type then some d else none
    | return
  let nE := d.type.getArg! 0
  let some n := nE.nat? | return
  let mut todo ← sumTerms (← instantiateMVars (← g.getType))
  if todo.isEmpty then return
  let mut seen : Array Expr := #[]
  let mut g := g
  let mut i := 0
  while !todo.isEmpty do
    let s := todo.back!
    todo := todo.pop
    if seen.contains s then continue
    seen := seen.push s
    let some pf ← g.withContext (sumFact? d.toExpr nE n s) | continue
    let ty ← g.withContext (inferType pf)
    let (_, g') ← (← g.assert (Name.mkSimple s!"hsum_{i}") ty pf).intro1P
    g := g'
    i := i + 1
    for t in ← sumTerms ty do
      unless seen.contains t do todo := todo.push t
  -- one variable per sum, everywhere
  g.withContext do
    let mut sums := #[]
    for h in (← getLCtx) do
      unless h.isImplementationDetail do
        for t in ← sumTerms (← instantiateMVars h.type) do
          unless sums.contains t do sums := sums.push t
    for t in ← sumTerms (← instantiateMVars (← g.getType)) do
      unless sums.contains t do sums := sums.push t
    let hyps := (← getLCtx).foldl (init := #[]) fun acc h =>
      if h.isImplementationDetail then acc else acc.push h.fvarId
    let args := (List.range sums.size).zip sums.toList |>.map fun (j, t) =>
      ({ expr := t, xName? := some (Name.mkSimple s!"sum_{j}") } : GeneralizeArg)
    let (_, _, g') ← g.generalizeHyp args.toArray hyps
    replaceMainGoal [g']
  -- a fact reads the storage between two writes: as a read after a write
  if i > 0 then
    let names := (List.range i).map fun j => mkIdent (Name.mkSimple s!"hsum_{j}")
    evalTactic (← `(tactic| try simp only [Ratsol.Spec.slotWord_updateStorage] at $(names.toArray)*))

end Ratsol.VC
