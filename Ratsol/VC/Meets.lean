import Ratsol.Spec.Lemmas
import Ratsol.VC.Loop

/-!
# `Meets` as one goal per function

`Meets i code text` is a statement about the text of a specification: it holds when the text checks
against the interface and every theorem it asks for holds. `meets_goals` turns it into the theorems
themselves, one goal per specified function, tagged with the function's signature and written out in
terms of the call (`call`, `callReverted`, `storageAfter`, `returnData`, `slotWord`), so that a
tactic can prove them one by one.

How: the checked specification (`checkText i text`, a `Checked`) is data. The tactic evaluates it
with the compiled code (`evalExpr`), turns the result back into a term (`ToExpr`) and uses the
equation `checkText i text = .ok c` with `meets_of_checkText`. That equation is proved by `Eq.refl`
and checked by the kernel when the declaration is added, which evaluates `checkText` itself: the
compiled evaluation only proposes `c`, it is not trusted. Each goal is then `c.statement code f` for
a function `f` of `c`, with the definitions of the statement unfolded and the arguments named after
the parameters.

If the specification does not check (an unknown name, a function missing from it, ...), the tactic
fails with `checkText`'s message, which gives the line and column in the text.

`vc_meets` proves the goals: for each function it introduces the call (storage `σ`, `caller`,
`value` as `ofNat value` with `hvalue : value < 2 ^ 256`, the arguments under the parameters' names
with their bounds, the `requires` as `hrequires`, and `hinj` for the keccak256 hypothesis of a
contract with a mapping), and proves the two halves of the statement with `vc_loop`: the revert
half under `hreverts_if`, the other under `hnot_reverts_if`. Nothing in it is specific to a contract.
-/

namespace Ratsol.VC

open Lean Meta Elab Tactic Ratsol.Spec

deriving instance ToExpr for Ratsol.Abi.SolType
deriving instance ToExpr for Ratsol.Spec.Syntax.Param
deriving instance ToExpr for Ratsol.Layout.Field
deriving instance ToExpr for Ratsol.Spec.Term, Ratsol.Spec.Formula
deriving instance ToExpr for Ratsol.Spec.FunSpec
deriving instance ToExpr for Ratsol.Spec.Checked

private unsafe def evalCheckedImpl (e : Expr) : MetaM (Except String Checked) :=
  evalExpr (Except String Checked)
    (mkApp2 (mkConst ``Except [0, 0]) (mkConst ``String) (mkConst ``Checked)) e

/-- The value of `e : Except String Checked`, computed by the compiled code. -/
@[implemented_by evalCheckedImpl]
private opaque evalChecked (e : Expr) : MetaM (Except String Checked)

/-- `∀ x ∈ [], P x`. -/
theorem forall_mem_nil' {α : Type} (P : α → Prop) : ∀ x ∈ ([] : List α), P x := by simp

/-- `∀ x ∈ a :: l, P x` from `P a` and `∀ x ∈ l, P x`. -/
theorem forall_mem_cons' {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a)
    (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x :=
  List.forall_mem_cons.2 ⟨ha, hl⟩

/-- Unfolds a function's statement (`Checked.statement code f` with `f` known) into a proposition
    about the call. -/
syntax "unfold_statement" : tactic
macro_rules | `(tactic| unfold_statement) => `(tactic|
  simp only [Ratsol.Spec.Checked.statement, Ratsol.Spec.FunSpec.statement, Ratsol.Spec.forallArgs,
    Ratsol.Spec.assuming, Ratsol.Spec.Formula.holds, Ratsol.Spec.Term.eval, Ratsol.Spec.Env.storage,
    Ratsol.Spec.Succeeds, Ratsol.Abi.SolType.bound, List.map, List.getD_cons_zero,
    List.getD_cons_succ, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one])

/-- Gives the binders named `x` along the spine of `∀`s of `e`, in order, the names `names`: the
    statement binds every argument as `x` (`forallArgs`), the goal shows the parameters' names. -/
def nameArgs : Expr → List String → Expr
  | .forallE n t b bi, a :: as =>
    if n == `x then .forallE (Name.mkSimple a) t (nameArgs b as) bi
    else .forallE n t (nameArgs b (a :: as)) bi
  | e, _ => e

/-- Replaces the goal `Meets i code text` by one goal per function of the specification, in the
    order written: `c.statement code f`, unfolded. Each goal is tagged with the function's
    signature.
    Returns the checked specification and, for each function, its goal; the goal list of the tactic
    state is left as it was. -/
def meetsGoals (g : MVarId) : TacticM (Checked × List (FunSpec × MVarId)) := g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let_expr Ratsol.Spec.Meets i code text := ty
    | throwError "the goal is not `Meets interface code text`:{indentExpr ty}"
  let checked := mkApp2 (mkConst ``checkText) i text
  if checked.hasFVar || checked.hasMVar then
    throwError
      "the interface and the specification must not depend on local variables:{indentExpr checked}"
  let r ← try evalChecked checked catch e =>
    throwError "cannot evaluate the specification{indentExpr checked}\n{e.toMessageData}"
  let c ← match r with
    | .ok c => pure c
    | .error msg => throwError "the specification does not check against the interface: {msg}"
  let cE := toExpr c
  let exceptTy := mkApp2 (mkConst ``Except [0, 0]) (mkConst ``String) (mkConst ``Checked)
  let okE := mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``String) (mkConst ``Checked) cE
  -- checked by the kernel, which evaluates `checkText` again
  let h ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [1]) exceptTy okE) (← mkEq checked okE)
  let funTy := mkConst ``FunSpec
  let P := mkApp2 (mkConst ``Checked.statement) cE code
  let mut goals := #[]
  for f in c.functions do
    let m ← mkFreshExprSyntheticOpaqueMVar (mkApp P (toExpr f)) (Name.mkSimple f.signature)
    goals := goals.push (f, m.mvarId!)
  let mut hs := mkApp2 (mkConst ``forall_mem_nil') funTy P
  let mut tail : List FunSpec := []
  for (f, m) in goals.reverse do
    hs := mkAppN (mkConst ``forall_mem_cons') #[funTy, P, toExpr f, toExpr tail, .mvar m, hs]
    tail := f :: tail
  g.assign (mkAppN (mkConst ``meets_of_checkText) #[i, code, text, cE, h, hs])
  let gs ← getGoals
  let mut out := []
  for (f, m) in goals do
    setGoals [m]
    evalTactic (← `(tactic| unfold_statement))
    for m' in ← getGoals do
      let m'' ← m'.replaceTargetDefEq (nameArgs (← m'.getType) (f.params.map (·.name)))
      out := out ++ [(f, m'')]
  setGoals gs
  return (c, out)

/-- Replaces the goal `Meets interface code text` by the theorems the specification asks for, one
    goal per function, tagged with its signature (`case «setOwner(address)» => …`). -/
elab "meets_goals" : tactic => do
  let (_, goals) ← meetsGoals (← getMainGoal)
  replaceMainGoal (goals.map (·.2))

/-- The names the proof of a function's statement gives the call's parts. -/
def reservedNames : List String :=
  ["σ", "caller", "value", "hvalue", "hinj", "hrequires", "hreverts_if", "hnot_reverts_if"]

/-- The names of a function's arguments and of their bounds: the parameters' names, `h` before them
    for the bounds, or `argI`/`hargI` where those clash with the names of the other parts or of the
    branch conditions (`vc_0`, …). -/
def argNames (f : FunSpec) : List (Name × Name) :=
  let names := f.params.map (·.name)
  (List.range names.length).zip names |>.map fun (i, x) =>
    let clash := reservedNames.contains x || reservedNames.contains ("h" ++ x) ||
      names.contains ("h" ++ x) || x.startsWith "vc_"
    if clash then (Name.mkSimple s!"arg{i}", Name.mkSimple s!"harg{i}")
    else (Name.mkSimple x, Name.mkSimple ("h" ++ x))

set_option hygiene false in
/-- One half of a function's statement, `p → q` about the call: introduces `p` as `h`, unfolds the
    call and runs `vc_loop`. Returns the goals left open. -/
def proveHalf (g : MVarId) (h : Name) : TacticM (List MVarId) := do
  setGoals [g]
  let h := mkIdent h
  evalTactic (← `(tactic| intro $h:ident))
  evalTactic (← `(tactic| try simp only [Ratsol.Spec.call, Ratsol.Yul.callReverted,
    Ratsol.Yul.storageAfter, Ratsol.Yul.returnData, EvmYul.Yul.callDispatcher,
    Ratsol.Yul.txStateWith, Ratsol.Layout.Field.get, Ratsol.Layout.bits] at $h:ident ⊢))
  evalTactic (← `(tactic| add_code_eqns))
  evalTactic (← `(tactic| vc_loop))
  getGoals

/-- The halves of a function's statement. -/
inductive Half where
  /-- `reverts_if → the call reverts`. -/
  | reverts
  /-- `¬reverts_if → the call ends normally, returns a value if it should, and ensures holds`. -/
  | succeeds

set_option hygiene false in
/-- Proves the statement of `f`, a goal of `meetsGoals`, as far as `vc_loop` goes. Returns, for each
    half, the goals left open. -/
def proveFun (c : Checked) (f : FunSpec) (g : MVarId) : TacticM (List (Half × List MVarId)) := do
  setGoals [g]
  if c.slotsHyp.isSome then evalTactic (← `(tactic| intro hinj))
  evalTactic (← `(tactic| intro σ caller value))
  evalTactic (← `(tactic| obtain ⟨value, hvalue, rfl⟩ := Ratsol.UInt256.exists_ofNat value))
  for (x, hx) in argNames f do
    evalTactic (← `(tactic| intro $(mkIdent x):ident $(mkIdent hx):ident))
  unless f.requires matches .tt do evalTactic (← `(tactic| intro hrequires))
  evalTactic (← `(tactic| constructor))
  let [rev, succ] ← getGoals | throwError "{f.signature}: the statement is not a conjunction"
  let r ← proveHalf rev `hreverts_if
  let s ← proveHalf succ `hnot_reverts_if
  return [(.reverts, r), (.succeeds, s)]

/-- Proves `Meets interface code text` by symbolic execution: `meets_goals`, then each function's
    statement by `vc_loop`, half by half. Leaves the goals it cannot close, tagged with the
    function's signature. -/
elab "vc_meets" : tactic => do
  let g :: rest ← getGoals | throwError "no goals to be proved"
  let (c, goals) ← meetsGoals g
  let mut left := []
  for (f, m) in goals do
    for (_, gs) in ← proveFun c f m do
      left := left ++ gs
  setGoals (left ++ rest)

end Ratsol.VC
