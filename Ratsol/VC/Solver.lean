import Smt
import Smt.Real
import Ratsol.VC.Meets

/-!
# Closing an open goal with an SMT solver

`vc_solver` tries to close a goal that `vc_loop` left open with the `smt` tactic of
[lean-smt](https://github.com/ufmg-smite/lean-smt): the goal goes to the cvc5 solver, and if the
solver finds its negation unsatisfiable, lean-smt rebuilds the solver's proof as a Lean proof, which
the kernel checks like any other. Nothing the solver says is trusted: a proof that does not check is
an error, and a proof that leaves steps open does not close the goal.

`vc_meets` runs it on each goal it leaves open when the option `ratsol.vc.solver` is set and this
module is imported. Without the module, `vc_meets` reports that the solver is not available.

lean-smt reads first-order goals on numbers (`Nat`, `Int`), propositions and functions on them. A
goal about a call is put in that form first, by steps that only make it stronger, so that a proof
of the new goal proves the old one:

1. the code equations are dropped and the goal is simplified as `vc_leaf` simplifies it (words of
   known size as numbers, powers of two as literals, words compared by their numbers), and a
   storage word is read through a function on slot numbers: `slotWord σ k` becomes
   `storageNat σ k.toNat`, and the slot of a mapping entry `(mappingSlot p k).toNat` becomes
   `entryNat p.toNat k.toNat`, that of a member of a struct in a mapping `memberNat p.toNat k.toNat i`. For
   a contract with such a mapping, the slots are compared by their keys before that (`vc_mapping_simp`);
2. for each such read, its bound is added (a word is below `2 ^ 256`), and for each pair of entries,
   what the collision freedom hypothesis (`MappingSlotsInjective n`) says of them, if the goal has
   one;
3. every other term that is not arithmetic, such as an address `caller.val`, becomes a variable,
   with its bound for an address or a word, and so do the functions `storageNat σ`, `entryNat` and
   `memberNat`: the solver only knows that they are functions;
4. the hypotheses that are still not in the solver's language are dropped.

When the goal is not closed, the tactic fails with a message that says why: the solver found a
model (the goal may be false, or the steps above lost what proves it), it gave up, its proof could
not be rebuilt in full, or the goal could not be put in its language.
-/

namespace Ratsol.VC.Solver

open Lean Meta Elab Tactic EvmYul Ratsol.Spec Ratsol.Layout

/-- The word in slot `n` of `σ`, as a number. -/
def storageNat (σ : Storage) (n : Nat) : Nat := slotWord σ (.ofNat n)

/-- The slot of the entry for key `k` of the mapping at slot `p`, as a number. -/
def entryNat (p k : Nat) : Nat := (mappingSlot (.ofNat p) (.ofNat k)).toNat

/-- The `i`-th slot of the struct for key `k` in the mapping at slot `p`, as a number. -/
def memberNat (p k i : Nat) : Nat := (memberSlot (.ofNat p) (.ofNat k) i).toNat

theorem slotWord_eq_storageNat (σ : Storage) (k : UInt256) :
    slotWord σ k = storageNat σ k.toNat := by
  simp only [storageNat, Ratsol.UInt256.ofNat_toNat]

theorem mappingSlot_toNat (p k : UInt256) :
    (mappingSlot p k).toNat = entryNat p.toNat k.toNat := by
  simp only [entryNat, Ratsol.UInt256.ofNat_toNat]

theorem memberSlot_toNat (p k : UInt256) (i : Nat) :
    (memberSlot p k i).toNat = memberNat p.toNat k.toNat i := by
  simp only [memberNat, Ratsol.UInt256.ofNat_toNat]

theorem word_eq_iff (a b : UInt256) : a = b ↔ a.toNat = b.toNat :=
  ⟨fun h => h ▸ rfl, Ratsol.UInt256.ext'⟩

theorem storageNat_lt (σ : Storage) (n : Nat) :
    storageNat σ n < 115792089237316195423570985008687907853269984665640564039457584007913129639936 :=
  Ratsol.UInt256.toNat_lt _

theorem entryNat_lt (p k : Nat) :
    entryNat p k < 115792089237316195423570985008687907853269984665640564039457584007913129639936 :=
  Ratsol.UInt256.toNat_lt _

theorem memberNat_lt (p k i : Nat) :
    memberNat p k i < 115792089237316195423570985008687907853269984665640564039457584007913129639936 :=
  Ratsol.UInt256.toNat_lt _

/-- The first half of collision freedom for two entries, as numbers: different pairs of mapping slot
    and address key have different slots. -/
theorem entryNat_inj {n : Nat} (hinj : MappingSlotsInjective n) (p₁ p₂ k₁ k₂ : Nat) :
    p₁ % 115792089237316195423570985008687907853269984665640564039457584007913129639936 < n →
    p₂ % 115792089237316195423570985008687907853269984665640564039457584007913129639936 < n →
    k₁ % 115792089237316195423570985008687907853269984665640564039457584007913129639936 <
      1461501637330902918203684832716283019655932542976 →
    k₂ % 115792089237316195423570985008687907853269984665640564039457584007913129639936 <
      1461501637330902918203684832716283019655932542976 →
    entryNat p₁ k₁ = entryNat p₂ k₂ →
    p₁ % 115792089237316195423570985008687907853269984665640564039457584007913129639936 =
        p₂ % 115792089237316195423570985008687907853269984665640564039457584007913129639936 ∧
      k₁ % 115792089237316195423570985008687907853269984665640564039457584007913129639936 =
        k₂ % 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
  intro hp₁ hp₂ hk₁ hk₂ he
  have h := hinj.1 (.ofNat p₁) (.ofNat p₂) (.ofNat k₁) (.ofNat k₂)
    (by rw [Ratsol.UInt256.toNat_ofNat]; exact hp₁) (by rw [Ratsol.UInt256.toNat_ofNat]; exact hp₂)
    (by rw [Ratsol.UInt256.toNat_ofNat]; exact hk₁) (by rw [Ratsol.UInt256.toNat_ofNat]; exact hk₂)
    (Ratsol.UInt256.ext' he)
  rw [Ratsol.UInt256.ofNat_eq_ofNat, Ratsol.UInt256.ofNat_eq_ofNat] at h
  exact h

/-- The second half of collision freedom for an entry, as numbers: its slot is no static slot. -/
theorem entryNat_ge {n : Nat} (hinj : MappingSlotsInjective n) (p k : Nat) :
    p % 115792089237316195423570985008687907853269984665640564039457584007913129639936 < n →
    k % 115792089237316195423570985008687907853269984665640564039457584007913129639936 <
      1461501637330902918203684832716283019655932542976 →
    n ≤ entryNat p k := by
  intro hp hk
  exact hinj.2 (.ofNat p) (.ofNat k) (by rw [Ratsol.UInt256.toNat_ofNat]; exact hp)
    (by rw [Ratsol.UInt256.toNat_ofNat]; exact hk)

/-- Compares the slots by their keys, if the contract has a mapping to a struct of several slots. -/
elab "vc_member_simp" : tactic => do
  if (← getGoals).isEmpty then return
  let has ← withMainContext do
    return (← getLCtx).any fun d => !d.isImplementationDetail && isMembersHyp d.type
  if has then evalTactic (← `(tactic| vc_mapping_simp))

/-- Step 1: drops the code equations and simplifies the goal as `vc_leaf` does, with storage words
    and entry slots read through `storageNat` and `entryNat`. -/
syntax "vc_solver_normalize" : tactic
macro_rules | `(tactic| vc_solver_normalize) => `(tactic| (
  clear_code_eqns
  try vc_sum_facts
  try vc_member_simp
  try simp (config := { implicitDefEqProofs := false }) (disch := vc_hyp_disch) only
    [Ratsol.VC.exists_returned_word, Ratsol.VC.exists_returned_word_only,
    Ratsol.VC.exists_returned_scaled_word, Ratsol.VC.exists_returned_scaled_word_only,
    Ratsol.VC.exists_returned_signed_word, Ratsol.VC.exists_returned_signed_word_only,
    Ratsol.VC.signExtend_mod, Ratsol.VC.signExtend_mod_word, Ratsol.VC.signedValue_signExtend,
    Ratsol.Math.signedValue, Ratsol.Abi.signExtend, Nat.reduceSub, ne_eq,
    Ratsol.VC.addr_eq_iff, Ratsol.UInt256.land_ofNat, Ratsol.VC.ofUInt256_ofNat_val,
    Ratsol.VC.Solver.slotWord_eq_storageNat, Ratsol.VC.Solver.mappingSlot_toNat,
    Ratsol.VC.Solver.memberSlot_toNat, Ratsol.VC.Solver.word_eq_iff,
    Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt, Ratsol.VC.orSep,
    Ratsol.VC.andMask, Ratsol.VC.readDiv, Ratsol.VC.readMod, Ratsol.VC.castDiv, Ratsol.VC.castMod,
    Nat.reducePow, Int.reducePow, Nat.reduceMul, Nat.reduceMod, Nat.pow_zero,
    Nat.div_one, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Ratsol.UInt256.ofNat_eq_ofNat,
    Option.some.injEq, exists_eq_left', exists_eq_left, Option.some_inj, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, Nat.mod_mod_of_dvd, Int.toNat_natCast, and_true, true_and] at *))

/-- Functions whose applications stay as they are: arithmetic, casts and literals on numbers. -/
def arithHeads : List Name :=
  [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``Neg.neg, ``Nat.cast,
    ``NatCast.natCast, ``IntCast.intCast, ``Int.cast, ``OfNat.ofNat, ``ite, ``Nat.succ]

/-- Connectives and relations whose applications stay as they are, in a proposition. -/
def logicHeads : List Name :=
  [``And, ``Or, ``Not, ``Iff, ``Eq, ``Ne, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge, ``ite, ``True,
    ``False, ``Bool.true, ``Bool.false]

/-- Is `t` a type the solver reads: `Nat`, `Int`, `Bool` or `Prop`? -/
def isSolverSort (t : Expr) : MetaM Bool := do
  let t ← whnfR t
  return t.isConstOf ``Nat || t.isConstOf ``Int || t.isConstOf ``Bool || t.isProp

/-- What step 3 makes variables of, and what step 2 needs: the terms of `e` that are not arithmetic
    (without bound variables in them), the reads `storageNat σ n`, the entries `entryNat p k` and the
    members `memberNat p k i`. -/
structure Atoms where
  atoms : Array Expr := #[]
  reads : Array Expr := #[]
  entries : Array Expr := #[]
  members : Array Expr := #[]

/-- Collects the atoms of `e`, a term of a type the solver reads. -/
partial def collect (e : Expr) : StateT Atoms MetaM Unit := do
  let e := e.consumeMData
  match e with
  | .fvar _ | .lit _ | .sort _ | .bvar _ => return
  | .forallE _ d b _ => collect d; collect b
  | .lam _ d b _ => collect d; collect b
  | .letE _ t v b _ => collect t; collect v; collect b
  | .mdata _ b => collect b
  | .proj _ _ b => addAtom e b
  | _ =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if let some n := f.constName? then
      if n == ``Exists then
        args.forM collect
        return
      if n == ``Ratsol.VC.Solver.storageNat && args.size == 2 then
        modify fun s => if s.reads.contains e then s else { s with reads := s.reads.push e }
        collect args[1]!
        return
      if n == ``Ratsol.VC.Solver.entryNat && args.size == 2 then
        modify fun s => if s.entries.contains e then s else { s with entries := s.entries.push e }
        collect args[0]!; collect args[1]!
        return
      if n == ``Ratsol.VC.Solver.memberNat && args.size == 3 then
        modify fun s => if s.members.contains e then s else { s with members := s.members.push e }
        collect args[0]!; collect args[1]!
        return
      -- the arguments that are types or instances are no atoms (`addAtom`)
      if arithHeads.contains n || logicHeads.contains n then
        args.forM collect
        return
    addAtom e e
where
  /-- `e` becomes a variable, unless it has bound variables or is not a number or a proposition. -/
  addAtom (e _ : Expr) : StateT Atoms MetaM Unit := do
    if e.hasLooseBVars then return
    unless ← isSolverSort (← inferType e) do return
    modify fun s => if s.atoms.contains e then s else { s with atoms := s.atoms.push e }

/-- A bound for atom `a`, if it is the value of a `Fin` with a bound the kernel computes, or the
    number of a word. -/
def atomBound? (a : Expr) : MetaM (Option Expr) := do
  if a.isAppOfArity ``Fin.val 2 then
    let n ← whnf (a.getArg! 0)
    if let some k := n.rawNatLit? then
      let pf ← mkAppM ``Fin.isLt #[a.getArg! 1]
      return some (← mkExpectedTypeHint pf (← mkAppM ``LT.lt #[a, mkNatLit k]))
  if a.isAppOfArity ``EvmYul.UInt256.toNat 1 then
    return some (← mkAppM ``Ratsol.UInt256.toNat_lt #[a.getArg! 0])
  return none

/-- Adds `pf` as a hypothesis of the main goal. -/
def addFact (pf : Expr) : TacticM Unit := do
  let g ← getMainGoal
  let (_, g) ← (← g.assert (← mkFreshUserName `vc_fact) (← inferType pf) pf).intro1P
  replaceMainGoal [g]

/-- The collision freedom hypotheses of the context, with their `n`. -/
def injHyps : MetaM (Array (Expr × Expr)) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Ratsol.Layout.MappingSlotsInjective 1 then
      out := out.push (d.toExpr, t.getArg! 0)
  return out

/-- The atoms of the propositions of the context and of the goal. -/
def contextAtoms : TacticM Atoms := do
  let g ← getMainGoal
  g.withContext do
    let mut props := #[← instantiateMVars (← g.getType)]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if ← isProp d.type then props := props.push (← instantiateMVars d.type)
    let (_, s) ← (props.forM collect).run {}
    return s

/-- Steps 2 and 3 on the main goal: the facts about reads, entries, members and atoms, then the atoms and
    the functions as variables. -/
def abstract : TacticM Unit := withMainContext do
  let s ← contextAtoms
  for r in s.reads do
    addFact (← mkAppM ``storageNat_lt #[r.getArg! 0, r.getArg! 1])
  for e in s.entries do
    addFact (← mkAppM ``entryNat_lt #[e.getArg! 0, e.getArg! 1])
  for e in s.members do
    addFact (← mkAppM ``memberNat_lt #[e.getArg! 0, e.getArg! 1, e.getArg! 2])
  for (h, _) in ← injHyps do
    for e in s.entries do
      addFact (← mkAppM ``entryNat_ge #[h, e.getArg! 0, e.getArg! 1])
    for e₁ in s.entries do
      for e₂ in s.entries do
        unless e₁ == e₂ do
          addFact (← mkAppM ``entryNat_inj
            #[h, e₁.getArg! 0, e₂.getArg! 0, e₁.getArg! 1, e₂.getArg! 1])
  for a in s.atoms do
    if let some pf ← atomBound? a then addFact pf
  -- the atoms and the functions become variables in the goal with every proposition reverted
  let g ← getMainGoal
  g.withContext do
    let mut props := #[]
    for d in ← getLCtx do
      if !d.isImplementationDetail && (← isProp d.type) then props := props.push d.fvarId
    let (reverted, g) ← g.revert props (preserveOrder := true)
    let mut funs : Array Expr := #[]
    for r in s.reads do
      let f := r.appFn!
      unless funs.contains f do funs := funs.push f
    unless s.entries.isEmpty do funs := funs.push (mkConst ``Ratsol.VC.Solver.entryNat)
    unless s.members.isEmpty do funs := funs.push (mkConst ``Ratsol.VC.Solver.memberNat)
    let args := (funs ++ s.atoms).map fun e => ({ expr := e } : GeneralizeArg)
    let (_, g) ← g.generalize args
    let (_, g) ← g.introNP reverted.size
    replaceMainGoal [g]

/-- Is every constant of `e` one the solver reads: arithmetic, a connective, a relation, one of its
    types, or an instance of them? -/
def inFragment (e : Expr) : MetaM Bool :=
  e.getUsedConstants.allM fun c => do
    return arithHeads.contains c || logicHeads.contains c || c == ``Exists || c == ``Nat ||
      c == ``Int || c == ``Bool || (← isInstance c)

/-- Step 4 and the solver: `smt` on the main goal with the hypotheses that are in the solver's
    language. Closes the goal, or fails with why it could not. -/
def runSmt (timeout : Nat) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let mut hints := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← isProp d.type) && (← inFragment (← instantiateMVars d.type)) then
      hints := hints.push d.toExpr
  let r ← try Smt.smt { timeout := some timeout } g hints
    catch e => throwError "the goal is not in the solver's language: {e.toMessageData}"
  match r with
  | .sat _ => throwError "the solver found a model of the hypotheses and the negated goal \
      (the goal may be false, or the steps that put it in the solver's language lost what proves it)"
  | .unknown why => throwError "the solver gave up: {why}"
  | .unsat [] _ => replaceMainGoal []
  | .unsat holes _ =>
    -- steps of the solver's proof that lean-smt could not rebuild, as goals: try to close them
    let mut left := 0
    for h in holes do
      let rest ← try evalTacticAt (← `(tactic| first | omega | decide | (simp; done))) h
        catch _ => pure [h]
      left := left + rest.length
    if left == 0 then replaceMainGoal []
    else throwError "the solver found no model, but {left} of {holes.length} steps of its proof \
      could not be rebuilt in Lean"

register_option ratsol.vc.solverTimeout : Nat := {
  defValue := 10
  descr := "the time limit of the solver for one goal of vc_solver, in seconds"
}

/-- Runs the steps and the solver on a copy of the main goal, checks the proof with the kernel at
    once, as an auxiliary theorem, and closes the goal with it. A proof that lean-smt rebuilt wrongly
    is then an error of this tactic, which the caller can report, rather than an error of the
    declaration the goal belongs to. -/
elab_rules : tactic
  | `(tactic| vc_solver) => focus do
    let g ← getMainGoal
    let s ← saveState
    try
      let copy ← g.withContext do mkFreshExprSyntheticOpaqueMVar (← g.getType)
      setGoals [copy.mvarId!]
      evalTactic (← `(tactic| vc_solver_normalize))
      unless (← getGoals).isEmpty do
        abstract
        runSmt (ratsol.vc.solverTimeout.get (← getOptions))
      let pf ← instantiateMVars copy
      if pf.hasExprMVar then throwError "the proof has holes"
      let thm ← g.withContext do
        -- checked now rather than in a background task, so that a rejection is caught here
        try withOptions (·.setBool `Elab.async false) do
            mkAuxTheorem (← instantiateMVars (← g.getType)) pf
        catch e => throwError "the kernel rejected the proof rebuilt from the solver's: \
          {e.toMessageData}"
      g.assign thm
      setGoals []
    catch e =>
      s.restore
      throw e

end Ratsol.VC.Solver
