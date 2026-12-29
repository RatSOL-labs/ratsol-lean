import Ratsol.Spec.Lemmas
import Ratsol.VC.Division
import Ratsol.VC.Loop
import Ratsol.VC.Prove
import Ratsol.VC.Smt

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

`establishes_goal` does the same for `Establishes i params deploy text`, the statement that a
deployment establishes the invariant: one goal, `c.initStatement params deploy` unfolded, through
`establishes_of_checkText`. It only states the goal; the proof is about the contract's creation code
and is left to the caller.

`vc_meets` proves the goals: for each function it introduces the contract's address `self` and the values
`immutables` of its immutables, if the statement is about any, then the call (storage `σ`, `caller`,
`value` as `ofNat value` with `hvalue : value < 2 ^ 256`, the arguments under the parameters' names
with their bounds, the `requires` as `hrequires`, `hinj` for the keccak256 hypothesis of a
contract with a mapping, and `hslots_0`, `hslots_1`, … for what the statement assumes of the entries
`m[a][b]` the specification names; for `receive` and `fallback` no arguments, and for `fallback` the
calldata `calldata` with `hcalldata` and `hunmatched`, that it selects no function and does not go to
`receive`), and proves the two halves of the statement with `vc_loop`: the revert
half under `hreverts_if`, the other under `hnot_reverts_if`. Nothing in it is specific to a
contract.

If goals are left open, `vc_meets` fails with a report: for each function whose statement is not
proved, the half that is not (`when reverts_if holds, the call must revert`, or the success half)
and each open goal, one per path through the code, made easier to read (`vc_tidy`): without the
code, with words of known size simplified and bounds written as powers of two. On a mutant, such a
goal is usually `False` under the branch conditions that lead to the wrong behaviour.

With the option `ratsol.vc.jsonReport` set, `vc_meets` also logs, as information, one JSON object
per function of the specification, for a program that reads Lean's messages (`lean --json`):
`{"ratsol": "function", "signature": …, "status": …, "open": […], "error": …}`, where the status is
`proved`, `open` (goals left open, listed under `open` by half of the statement, or an error) or
`notTried` (not attempted for lack of heartbeats). With each half's `goals` come its `queries`, one
per goal: the goal as an SMT-LIB query whose models are candidate counterexamples
(`Ratsol.VC.Smt.query`), or `null` if it could not be written.

With the option `ratsol.vc.solver` set, `vc_meets` first tries to close each goal it leaves open
with `vc_solver` (`Ratsol.VC.Solver`, which must be imported): an SMT solver whose proof is rebuilt
in Lean and checked by the kernel. A goal it does not close stays open, with the reason, which the
report gives after the goal (`solver: …`) and the JSON object in its half's `solver`, one per goal
(absent without the option). The solver's steps on one goal have their own heartbeats
(`ratsol.vc.solverHeartbeats`), within what is left of `maxHeartbeats`: running out of them is a
reason too, and leaves the heartbeats of the rest of the proof alone.

lean-smt, which the solver module imports, brings much of Mathlib and its simp lemmas, which change
what `simp` does in the steps of `vc_meets`. So in a file that imports it, `vc_meets` runs its steps
with the default simp set of a file without lean-smt, and only `vc_solver` with the full one
(`withoutSmtSimpSet`): importing the solver never leaves open a goal that the steps close without it.
A tactic can change the simp set only when its declaration is not elaborated in parallel with the
file, so there `vc_meets` needs `set_option Elab.async false`, and says so without it.
-/

register_option ratsol.vc.jsonReport : Bool := {
  defValue := false
  descr := "vc_meets also logs the result of each function of the specification as a JSON object"
}

register_option ratsol.vc.solver : Bool := {
  defValue := false
  descr := "vc_meets tries to close the goals it leaves open with vc_solver (Ratsol.VC.Solver)"
}

register_option ratsol.vc.solverHeartbeats : Nat := {
  defValue := 200000
  descr := "the heartbeats (in thousands, as maxHeartbeats) of vc_solver on one goal of vc_meets, \
    within what is left of maxHeartbeats; 0 for only that"
}

/-- Closes the main goal with an SMT solver whose proof is rebuilt in Lean, or fails with the
    reason it could not. Defined in `Ratsol.VC.Solver`; without that module it has no meaning. -/
syntax (name := vcSolver) "vc_solver" : tactic

namespace Ratsol.VC

open Lean Meta Elab Tactic Ratsol.Spec

deriving instance ToExpr for Ratsol.Abi.SolType
deriving instance ToExpr for Ratsol.Spec.Syntax.Param
deriving instance ToExpr for Ratsol.Layout.Field
deriving instance ToExpr for Ratsol.Spec.Term, Ratsol.Spec.Formula
deriving instance ToExpr for Ratsol.Spec.Entry
deriving instance ToExpr for Ratsol.Spec.EmitArg
deriving instance ToExpr for Ratsol.Spec.EmitSpec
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
    about the call. A power of literals, such as `10 ** 18`, becomes its value. -/
syntax "unfold_statement" : tactic
macro_rules | `(tactic| unfold_statement) => `(tactic|
  simp only [Ratsol.Spec.Checked.statement, Ratsol.Spec.Checked.assumingMembers,
    Ratsol.Spec.Checked.statementAnywhere, Ratsol.Layout.memberSlot_zero,
    Ratsol.Spec.forallSelf, Ratsol.Spec.forallImmutables, Ratsol.Spec.FunSpec.statement,
    Ratsol.Spec.Entry.forallCalls, Ratsol.Spec.forallArgs,
    Ratsol.Spec.forallGhosts, Ratsol.Spec.andAlso, Ratsol.Spec.andEmitted,
    Ratsol.Spec.EmitSpec.expected, Ratsol.Spec.assuming, Ratsol.Spec.Formula.holds,
    Ratsol.Spec.Term.eval, Ratsol.Spec.Env.storage, Ratsol.Spec.Succeeds, Ratsol.Spec.existsResults,
    Ratsol.Spec.wordBytes, Ratsol.Abi.SolType.bound,
    Ratsol.Abi.encodeArgs_nil, Ratsol.Abi.encodeArgs_cons, Ratsol.Abi.SolType.encode,
    Ratsol.Abi.signExtend_word, Nat.reduceSub, Nat.reduceMul, Nat.pow_zero, Nat.one_mul, List.map,
    List.length_nil, List.length_cons, Nat.zero_add, Nat.reduceAdd, List.getD_cons_zero,
    List.getD_cons_succ, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Ratsol.VC.truncDiv,
    Ratsol.VC.truncMod, Int.reduceToNat, Int.reducePow])

/-- Gives the binders named `x` along the spine of `∀`s of `e`, in order, the names `names`: the
    statement binds every argument as `x` (`forallArgs`), the goal shows the parameters' names. -/
def nameArgs : Expr → List String → Expr
  | .forallE n t b bi, a :: as =>
    if n == `x then .forallE (Name.mkSimple a) t (nameArgs b as) bi
    else .forallE n t (nameArgs b (a :: as)) bi
  | e, _ => e

/-- The specification written in `text`, checked against the interface `i`: the value `c` of
    `checkText i text`, as data and as a term, and a proof of `checkText i text = .ok c`, which
    the kernel checks by evaluating `checkText` again. Fails with `checkText`'s message if the
    specification does not check. -/
def checkedSpec (i text : Expr) : MetaM (Checked × Expr × Expr) := do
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
  return (c, cE, h)

/-- Replaces the goal `Meets i code text` by one goal per function of the specification, in the
    order written: `c.statement code f`, unfolded. Each goal is tagged with the function's
    signature.
    Returns the checked specification, the code and, for each function, its goal; the goal list of
    the tactic state is left as it was. -/
def meetsGoals (g : MVarId) : TacticM (Checked × Expr × List (FunSpec × MVarId)) :=
    g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let_expr Ratsol.Spec.Meets i code text := ty
    | throwError "the goal is not `Meets interface code text`:{indentExpr ty}"
  let (c, cE, h) ← checkedSpec i text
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
  return (c, code, out)

/-- Replaces the goal `Meets interface code text` by the theorems the specification asks for, one
    goal per function, tagged with its signature (`case «setOwner(address)» => …`). -/
elab "meets_goals" : tactic => do
  let (_, _, goals) ← meetsGoals (← getMainGoal)
  replaceMainGoal (goals.map (·.2))

/-- Replaces the goal `Establishes i params deploy text` by the statement about a deployment that
    the specification asks for, `c.initStatement params deploy` for the checked specification `c`,
    unfolded: under the keccak256 hypothesis if the specification has one, for any caller, value
    and constructor arguments, a deployment that ends with storage `σ` leaves the invariant true in
    `σ`, with the ghost variables at their initial values. The constructor parameters' types
    `params` are taken from the goal as they are: nothing compares them with the contract's
    constructor. The new goal keeps the name of the one it replaces. -/
elab "establishes_goal" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let_expr Ratsol.Spec.Establishes i params deploy text self := ty
    | throwError "the goal is not `Establishes interface params deploy text self`:{indentExpr ty}"
  let (_, cE, h) ← checkedSpec i text
  let m ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Checked.initStatement) cE params
    deploy self) (← g.getTag)
  g.assign (mkAppN (mkConst ``establishes_of_checkText) #[i, params, deploy, text, cE, self, h, m])
  replaceMainGoal [m.mvarId!]
  -- the arguments' words first: the arithmetic in them is computed, that of the fields is not
  evalTactic (← `(tactic|
    simp only [Ratsol.Spec.Checked.initStatement, Ratsol.Spec.Checked.assumingMembers,
      Ratsol.Spec.forallArgs, Ratsol.Abi.encodeArgs_nil,
      Ratsol.Abi.encodeArgs_cons, Ratsol.Abi.SolType.encode, Ratsol.Abi.signExtend_word,
      Nat.reduceSub, Nat.reduceMul, Nat.reducePow, Nat.one_mul]))
  evalTactic (← `(tactic|
    simp only [Ratsol.Spec.Formula.holds, Ratsol.Spec.Term.eval, Ratsol.Spec.Env.storage,
      Ratsol.Layout.memberSlot_zero,
      Ratsol.Abi.SolType.bound, List.map, List.getD_cons_zero, List.getD_cons_succ,
      Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Ratsol.Layout.Field.get, Ratsol.Layout.bits,
      Ratsol.Spec.cond_eq_if, Int.toNat_natCast, Ratsol.VC.truncDiv, Ratsol.VC.truncMod,
      Int.reduceToNat, Int.reducePow]))

/-- The names the proof of a function's statement gives the call's parts. -/
def reservedNames : List String :=
  ["self", "immutables", "σ", "caller", "value", "hvalue", "hinj", "hmembers", "hslots", "hinvariant",
    "hrequires", "hreverts_if", "hnot_reverts_if", "calldata", "hcalldata", "hunmatched", "calldataSize", "selector"]

/-- Is `x` like the names of the branch conditions (`vc_0`, …) or of what the statement assumes of
    slots (`hslots_0`, …)? -/
def isNumberedName (x : String) : Bool := x.startsWith "vc_" || x.startsWith "hslots_"

/-- The names of a function's arguments and of their bounds: the parameters' names, `h` before them
    for the bounds, or `argI`/`hargI` where those clash with the names of the other parts or of the
    branch conditions (`isNumberedName`). -/
def argNames (f : FunSpec) : List (Name × Name) :=
  let names := f.params.map (·.name)
  (List.range names.length).zip names |>.map fun (i, x) =>
    let clash := reservedNames.contains x || reservedNames.contains ("h" ++ x) ||
      names.contains ("h" ++ x) || isNumberedName x || isNumberedName ("h" ++ x)
    if clash then (Name.mkSimple s!"arg{i}", Name.mkSimple s!"harg{i}")
    else (Name.mkSimple x, Name.mkSimple ("h" ++ x))

/-- The names of the ghost variables' values before the call: the ghost variables' names, or
    `ghostI` where those clash with the names of the call's parts, of the arguments and their
    bounds, or of the branch conditions (`isNumberedName`). -/
def ghostNames (c : Checked) (f : FunSpec) : List Name :=
  let taken := reservedNames ++ (argNames f).flatMap fun (x, hx) => [x.toString, hx.toString]
  (List.range c.ghosts.length).zip (c.ghosts.map (·.1)) |>.map fun (i, x) =>
    if taken.contains x || isNumberedName x then Name.mkSimple s!"ghost{i}" else Name.mkSimple x

set_option hygiene false in
/-- One half of a function's statement, `p → q` about the call: introduces `p` as `h`, unfolds the
    call and runs `vc_loop`. Returns the goals left open. A key of a mapping written as an address
    (`ofNat (↑caller).toNat`) becomes the code's (`ofNat caller.val`), a conditional expression
    becomes an `if` (`cond_eq_if`), and a packed field becomes arithmetic on its slot's word
    (`Field.get`, `bits`), the form the code reads it in; `proveFun` does the same to `requires`. A
    clause that is `false` or `true` (no `reverts_if` gives `False → …` and `¬False → …`;
    `reverts_if true` gives `¬True → …`) closes its half when `h` is simplified, and the call is not
    run. -/
def proveHalf (g : MVarId) (h : Name) : TacticM (List MVarId) := do
  setGoals [g]
  let h := mkIdent h
  evalTactic (← `(tactic| intro $h:ident))
  evalTactic (← `(tactic| try simp only [Ratsol.Spec.call, Ratsol.Spec.callWith, Ratsol.Yul.callReverted,
    Ratsol.Yul.storageAfter, Ratsol.Yul.returnData, Ratsol.Yul.logsAfter, EvmYul.Yul.callDispatcher,
    Ratsol.Yul.txStateWith, Ratsol.Layout.Field.get, Ratsol.Layout.bits, not_true_eq_false,
    not_false_eq_true, Int.toNat_natCast, Ratsol.Spec.cond_eq_if] at $h:ident ⊢))
  if (← getGoals).isEmpty then return []
  evalTactic (← `(tactic| add_code_eqns))
  evalTactic (← `(tactic| vc_loop))
  getGoals

/-- The halves of a function's statement. -/
inductive Half where
  /-- `reverts_if → the call reverts`. -/
  | reverts
  /-- `¬reverts_if → the call ends normally, returns its values if it has any, and ensures holds`. -/
  | succeeds

set_option hygiene false in
/-- Introduces what the statement of `f` assumes of the slots of the entries `m[a][b]` the specification
    names (`FunSpec.slots`), one hypothesis `hslots_i` for each property, with the keys written as the
    code has them. -/
def introSlots (f : FunSpec) : TacticM Unit := do
  if let .tt := f.slots then return
  evalTactic (← `(tactic| intro hslots))
  evalTactic (← `(tactic| try simp only [Int.toNat_natCast, Ratsol.Layout.Field.get, Ratsol.Layout.bits,
    Nat.reduceMul, Nat.pow_zero, Nat.div_one, Nat.reducePow] at hslots))
  let rec split (i : Nat) : Formula → TacticM Unit
    | .and _ rest => do
      evalTactic (← `(tactic| obtain ⟨$(mkIdent (Name.mkSimple s!"hslots_{i}")):ident, hslots⟩ := hslots))
      split (i + 1) rest
    | _ => do
      liftMetaTactic fun g => g.withContext do
        return [← g.rename (← getLocalDeclFromUserName `hslots).fvarId (Name.mkSimple s!"hslots_{i}")]
  split 0 f.slots

set_option hygiene false in
/-- Introduces the calldata of a call to `fallback`, and splits on whether it is too short for a
    selector. If it is not, the word the dispatcher reads its selector from is `selectorOf calldata`,
    which is none of the contract's `selectors`: the two ways round, since the code may compare them
    either way (`vc_ne_symm`). Returns the two goals. -/
def introCalldata (selectors : List Nat) (hasReceive : Bool) : TacticM (List MVarId) := do
  evalTactic (← `(tactic| intro calldata hcalldata hunmatched))
  -- nothing is left of it for a contract with neither a function nor `receive`
  evalTactic (← `(tactic| simp only [Ratsol.Spec.Unmatched, List.mem_cons, List.not_mem_nil, or_false,
    not_or, ne_eq, true_implies, Bool.false_eq_true, false_implies, true_and, and_true,
    not_false_eq_true, implies_true] at hunmatched))
  evalTactic (← `(tactic| rcases Nat.lt_or_ge calldata.size 4 with hsize | hsize))
  let [short, long] ← getGoals | throwError "the split on the calldata's size failed"
  setGoals [long]
  evalTactic (← `(tactic| try simp only [ge_iff_le.1 hsize, true_implies] at hunmatched))
  for i in [0:selectors.length + (if hasReceive then 1 else 0) - 1] do
    let h := mkIdent (Name.mkSimple s!"hunmatched_{i}")
    evalTactic (← `(tactic| try obtain ⟨$h:ident, hunmatched⟩ := hunmatched))
  evalTactic (← `(tactic| try vc_ne_symm))
  evalTactic (← `(tactic| vc_calldata_selectors))
  return short :: (← getGoals)

set_option hygiene false in
/-- What an open goal about a call to `fallback` says of its calldata, in numbers: `calldataSize`, its
    size, and `selector`, its first 4 bytes. -/
def nameCalldata (g : MVarId) : TacticM MVarId := do
  let s ← saveState
  try
    setGoals [g]
    -- what only the execution needs
    liftMetaTactic fun g => g.withContext do
      let mut g := g
      for d in ← getLCtx do
        if [`hfind_cons, `calldata_selector].contains d.userName.eraseMacroScopes then
          g ← g.tryClear d.fvarId
      return [g]
    evalTactic (← `(tactic| generalize calldata.size = calldataSize at *))
    evalTactic (← `(tactic| try generalize Ratsol.Abi.selectorOf calldata = selector at *))
    evalTactic (← `(tactic| try clear calldata))
    let [g'] ← getGoals | throwError "not one goal"
    return g'
  catch _ =>
    s.restore
    return g

set_option hygiene false in
/-- Proves the statement of `f`, a goal of `meetsGoals`, as far as `vc_loop` goes. Returns, for each
    half, the goals left open. -/
def proveFun (c : Checked) (f : FunSpec) (g : MVarId) : TacticM (List (Half × List MVarId)) := do
  setGoals [g]
  if c.slotsHyp.isSome then
    evalTactic (← `(tactic| intro hinj))
    if c.membersHyp.isSome then evalTactic (← `(tactic| intro hmembers))
  if c.ownAddress then evalTactic (← `(tactic| intro self))
  if c.hasImmutables then evalTactic (← `(tactic| intro immutables))
  evalTactic (← `(tactic| intro σ caller value))
  evalTactic (← `(tactic| obtain ⟨value, hvalue, rfl⟩ := Ratsol.UInt256.exists_ofNat value))
  for x in ghostNames c f do
    evalTactic (← `(tactic| intro $(mkIdent x):ident))
  for (x, hx) in argNames f do
    evalTactic (← `(tactic| intro $(mkIdent x):ident $(mkIdent hx):ident))
  introSlots f
  -- the invariant before the call is an implication before `requires`, if there is one
  if c.hasInvariant then
    evalTactic (← `(tactic| intro hinvariant))
    evalTactic (← `(tactic| try simp only [not_true_eq_false, not_false_eq_true, Int.toNat_natCast,
      Ratsol.Spec.cond_eq_if, Ratsol.Layout.Field.get, Ratsol.Layout.bits] at hinvariant))
    -- an invariant that simplifies to `False` closes the goal
    if (← getGoals).isEmpty then return []
  -- `requires` is an implication before the two halves, unless the function has none
  if (← whnfR (← getMainTarget)).isArrow then
    evalTactic (← `(tactic| intro hrequires))
    evalTactic (← `(tactic| try simp only [not_true_eq_false, not_false_eq_true, Int.toNat_natCast,
      Ratsol.Spec.cond_eq_if, Ratsol.Layout.Field.get, Ratsol.Layout.bits] at hrequires))
    if (← getGoals).isEmpty then return []
  let cases ← match f.entry with
    | .fallback selectors hasReceive => introCalldata selectors hasReceive
    | _ => getGoals
  let mut r := []
  let mut s := []
  for g in cases do
    setGoals [g]
    evalTactic (← `(tactic| constructor))
    let [rev, succ] ← getGoals | throwError "{f.signature}: the statement is not a conjunction"
    r := r ++ (← proveHalf rev `hreverts_if)
    s := s ++ (← proveHalf succ `hnot_reverts_if)
  if let .fallback .. := f.entry then
    r ← r.mapM nameCalldata
    s ← s.mapM nameCalldata
  return [(.reverts, r), (.succeeds, s)]

/-- `2 ^ 256`, as a literal and as a power: for showing open goals. -/
theorem lit_two_pow_256 :
    (115792089237316195423570985008687907853269984665640564039457584007913129639936 : Nat)
      = 2 ^ 256 := rfl
/-- `2 ^ 256 - 1`, as a literal and as a power: for showing open goals. -/
theorem lit_two_pow_256_sub_one :
    (115792089237316195423570985008687907853269984665640564039457584007913129639935 : Nat)
      = 2 ^ 256 - 1 := rfl
/-- `2 ^ 160`, as a literal and as a power: for showing open goals. -/
theorem lit_two_pow_160 :
    (1461501637330902918203684832716283019655932542976 : Nat) = 2 ^ 160 := rfl
/-- `2 ^ 256`, as an integer literal and as a power: for showing open goals. -/
theorem int_lit_two_pow_256 :
    (115792089237316195423570985008687907853269984665640564039457584007913129639936 : Int)
      = 2 ^ 256 := rfl
/-- `2 ^ 256 - 1`, as an integer literal and as a power: for showing open goals. -/
theorem int_lit_two_pow_256_sub_one :
    (115792089237316195423570985008687907853269984665640564039457584007913129639935 : Int)
      = 2 ^ 256 - 1 := rfl

/-- Makes an open goal easier to read, for the report: drops the code equations, simplifies words of
    known size and double negations, writes the bounds as powers of two and drops facts that became
    `True`. A word is simplified by its bound only from the types and bounds of the call's values,
    not from the facts about the path: those may contradict each other, and anything would follow.
    If `vc_tidy` closes the goal or fails, the goal is shown as it was. -/
syntax "vc_tidy" : tactic
macro_rules | `(tactic| vc_tidy) => `(tactic| (
  clear_code_eqns
  simp (config := { failIfUnchanged := false }) (disch := (clear_path_facts; vc_omega)) only
    [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt, not_not, Nat.reduceMul, Nat.pow_zero,
    Nat.div_one, Nat.cast_ofNat, Nat.cast_zero, Int.toNat_natCast, ne_eq] at *
  simp (config := { failIfUnchanged := false }) only [Ratsol.VC.lit_two_pow_256,
    Ratsol.VC.lit_two_pow_256_sub_one, Ratsol.VC.lit_two_pow_160, Ratsol.VC.int_lit_two_pow_256,
    Ratsol.VC.int_lit_two_pow_256_sub_one, -Nat.reducePow, -Int.reducePow] at *))

/-- `g` after `vc_tidy`, without its case tag; `g` itself if `vc_tidy` closes it or fails. -/
def tidyGoal (g : MVarId) : TacticM MVarId := do
  let s ← saveState
  try
    setGoals [g]
    evalTactic (← `(tactic| vc_tidy))
    let [g'] ← getGoals | throwError "closed"
    let mut g' := g'
    for d in ← g'.withContext getLCtx do
      if !d.isImplementationDetail && (← instantiateMVars d.type).isConstOf ``True then
        g' ← g'.clear d.fvarId
    g'.setTag .anonymous
    return g'
  catch _ =>
    s.restore
    return g

/-- The values a function with the return types `ts` returns, in words: `a value of type bool`. -/
def describeReturns : List Ratsol.Abi.SolType → String
  | [] => "nothing"
  | [t] => s!"a value of type {t.name}"
  | ts => s!"values of the types {", ".intercalate (ts.map (·.name))}"

/-- What a half of the statement of `f` asks of the call, for the report, in a specification with
    an invariant if `inv`. -/
def Half.describe (f : FunSpec) (inv : Bool := false) : Half → String
  | .reverts => "when reverts_if holds, the call must revert"
  | .succeeds =>
    let ret := match f.returns with
      | [] => ""
      | ts => s!", return {describeReturns ts}"
    let events := if f.emits.isEmpty then "" else ", emit exactly the events of emits"
    let post := if inv then "ensures and the invariant must hold" else "ensures must hold"
    s!"when reverts_if does not hold, the call must end normally{ret}{events} and {post}"

/-- What `vc_meets` could not prove about a function: the goals left open in each half of its
    statement, tidied, or the error its proof stopped with. -/
inductive Failure where
  /-- For each half, the goals left open, each with why the solver did not close it, if it was
      tried. -/
  | goals (halves : List (Half × List (MVarId × Option String)))
  | error (e : MessageData)

/-- The report of `vc_meets` on what it could not prove, by function, and on the functions it did not
    try because the proof of an earlier one ran out of heartbeats. -/
def openReport (code : Expr) (c : Checked) (fails : Array (FunSpec × Failure))
    (skipped : List FunSpec) : MessageData := Id.run do
  let ghosts := if c.ghosts.isEmpty then "" else ", the ghost variables' values"
  let inv := if c.hasInvariant then " the invariant before the call (hinvariant)," else ""
  let mut msg := m!"vc_meets: could not prove that {code} meets the specification of \
    {c.contract}.\n\nEach goal below is left open on one path through the code. Its hypotheses are \
    the call (storage σ, caller, value{ghosts}, the arguments),{inv} the clause and the branch \
    conditions on the path (vc_0, vc_1, …). `⊢ False` means that on this path the call does not \
    do what the specification asks: if the hypotheses can all hold, they describe a \
    counterexample."
  for (f, r) in fails do
    match r with
    | .error e => msg := msg ++ m!"\n\n{f.signature}: the proof stopped with an error:\n{e}"
    | .goals halves =>
      for (h, gs) in halves do
        if gs.isEmpty then continue
        let n := if gs.length == 1 then "1 goal" else s!"{gs.length} goals"
        msg := msg ++ m!"\n\n{f.signature}: {h.describe f c.hasInvariant}; {n} left open:"
        for (g, note) in gs do
          msg := msg ++ m!"\n{MessageData.ofGoal g}"
          if let some n := note then msg := msg ++ m!"\nsolver: {n}"
  unless skipped.isEmpty do
    msg := msg ++ m!"\n\nNot tried, for lack of heartbeats (see `maxHeartbeats`): \
      {", ".intercalate (skipped.map (·.signature))}."
  return msg

/-- The result of the proof of `f`, for `ratsol.vc.jsonReport`: `proved` if `failure` is `none`,
    `notTried` if `skipped`, `open` otherwise. Goals are printed in their own context, so this must
    run before the state they live in is restored. -/
def functionJson (c : Checked) (f : FunSpec) (failure : Option Failure) (skipped : Bool) :
    MetaM Json := do
  let (status, opens, error) ← match skipped, failure with
    | true, _ => pure ("notTried", [], Json.null)
    | false, none => pure ("proved", [], Json.null)
    | false, some (.error e) => pure ("open", [], Json.str (← e.toString))
    | false, some (.goals halves) => do
      let roles : Smt.Roles := { args := (argNames f).map (·.1), ghosts := ghostNames c f }
      let opens ← (halves.filter (!·.2.isEmpty)).mapM fun (h, gs) => do
        let goals ← gs.mapM fun (g, _) => return Json.str (toString (← ppGoal g))
        -- a goal that cannot be written, even for lack of heartbeats, has no query
        let queries ← gs.mapM fun (g, _) =>
          tryCatchRuntimeEx (return (← Smt.query g roles).toJson) fun _ => return Json.null
        let solver := if gs.all (·.2.isNone) then [] else
          [("solver", Json.arr (gs.map fun (_, note) => match note with
            | some n => Json.str n
            | none => Json.null).toArray)]
        return Json.mkObj ([("requirement", Json.str (h.describe f c.hasInvariant)),
          ("goals", Json.arr goals.toArray), ("queries", Json.arr queries.toArray)] ++ solver)
      pure ("open", opens, Json.null)
  return Json.mkObj [("ratsol", "function"), ("signature", f.signature), ("status", status),
    ("open", Json.arr opens.toArray), ("error", error)]

/-- The default simp lemmas and simprocs, as a pair of states of their environment extensions. -/
abbrev SimpSet := SimpTheorems × Simprocs

/-- The default simp set of the environment. -/
def getSimpSet : CoreM SimpSet := do
  let env ← getEnv
  return (simpExtension.getState env, Simp.simprocExtension.getState env)

/-- Makes `s` the default simp set; nothing else of the environment changes. -/
def setSimpSet (s : SimpSet) : CoreM Unit :=
  modifyEnv fun env =>
    Simp.simprocExtension.modifyState (simpExtension.modifyState env fun _ => s.1) fun _ => s.2

/-- The modules the main module reaches from its imports without going through a module of
    lean-smt (`Smt`, `Smt.Real`, …): those it would have if lean-smt were not imported. -/
def modulesWithoutSmt (env : Environment) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := env.header.imports.map (·.module)
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if n.getRoot == `Smt || seen.contains n then continue
    seen := seen.insert n
    if let some i := env.getModuleIdx? n then
      for imp in env.header.moduleData[i.toNat]!.imports do todo := todo.push imp.module
  return seen

/-- The default simp set of the steps of `vc_meets`, and the full one of the file. -/
structure SimpSets where
  steps : SimpSet
  full : SimpSet

/-- With lean-smt imported (by `Ratsol.VC.Solver`), the default simp set without what only lean-smt
    brings, and the full one; `none` without lean-smt. lean-smt imports much of Mathlib, whose simp
    lemmas (thousands of them) change what `simp` does in the steps of `vc_meets`: with them, goals
    that those steps close without the solver stay open. So the steps run without them, as they do
    in a file that does not import the solver, and only `vc_solver`, whose rebuilt proofs need them,
    runs with them. -/
def withoutSmtSimpSet : CoreM (Option SimpSets) := do
  let env ← getEnv
  if (env.getModuleIdx? `Smt).isNone && (env.getModuleIdx? `Smt.Real).isNone then return none
  let keep := modulesWithoutSmt env
  -- a declaration of the main module has no module index, and is kept
  let smtOnly (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => !keep.contains env.header.moduleNames[i.toNat]!
    | none => false
  let (thms, procs) ← getSimpSet
  let thms' := thms.lemmaNames.fold (init := thms) fun s o => match o with
    | .decl n .. => if smtOnly n then s.eraseCore o else s
    | _ => s
  let procs' := procs.simprocNames.fold (init := procs) fun s n =>
    if smtOnly n then s.erase n else s
  return some { steps := (thms', procs'), full := (thms, procs) }

/-- Tries `vc_solver` on `g`: `none` if it closes `g`, otherwise `g` with why it did not. A missing
    `Ratsol.VC.Solver` is a reason too, and so is running out of heartbeats: the attempt has its own
    (`ratsol.vc.solverHeartbeats`), at most what is left of the declaration's, and a timeout or a
    deep recursion in it, runtime exceptions that `try` does not catch, are caught here so that the
    goal stays open with the others. With `sets`, the steps' simp set and the full one
    (`withoutSmtSimpSet`), `vc_solver` runs with the full one. -/
def trySolver (sets : Option SimpSets) (g : MVarId) :
    TacticM (Option (MVarId × Option String)) := do
  let s ← saveState
  let ctx ← readThe Core.Context
  let now ← IO.getNumHeartbeats
  let left? := if ctx.maxHeartbeats == 0 then none
    else some (ctx.maxHeartbeats - (now - ctx.initHeartbeats))
  let own := ratsol.vc.solverHeartbeats.get (← getOptions) * 1000
  -- 0 is no limit, as for `maxHeartbeats`
  let limit := match own, left? with
    | 0, none => 0
    | 0, some l => l
    | o, none => o
    | o, some l => min o l
  if left? == some 0 then
    return some (g, some "the solver was not tried: no heartbeats are left (see maxHeartbeats)")
  if let some sets := sets then setSimpSet sets.full
  let r ← tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with initHeartbeats := now, maxHeartbeats := limit })
      do
        setGoals [g]
        evalTactic (← `(tactic| vc_solver))
        unless (← getGoals).isEmpty do throwError "vc_solver left goals"
        return none)
    (fun e => return some e)
  let some e := r | do
    -- the closed goal's proof, an auxiliary theorem, stays in the environment
    if let some sets := sets then setSimpSet sets.steps
    return none
  s.restore
  let why ← if e.isMaxHeartbeat then
      pure "the solver ran out of heartbeats (see ratsol.vc.solverHeartbeats and maxHeartbeats)"
    else e.toMessageData.toString
  let why := if (why.splitOn "has not been implemented").length > 1 then
      "the solver is not available (Ratsol.VC.Solver is not imported)"
    else why
  return some (g, some why)

/-- The steps of `vc_meets`, with `sets` from `withoutSmtSimpSet`. -/
def vcMeetsCore (sets : Option SimpSets) : TacticM Unit := do
  let g :: rest ← getGoals | throwError "no goals to be proved"
  let s ← saveState
  let (c, code, goals) ← meetsGoals g
  let mut fails := #[]
  let mut skipped := []
  let mut outOfTime := false
  for (f, m) in goals do
    if outOfTime then
      skipped := skipped ++ [f]
      continue
    -- a timeout or a deep recursion is a runtime exception, which `try` does not catch
    let (r, runtime) ← tryCatchRuntimeEx
      (do
        let halves ← proveFun c f m
        let solver := ratsol.vc.solver.get (← getOptions)
        let halves ← halves.mapM fun (h, gs) => do
          let gs ← if solver then gs.filterMapM (trySolver sets) else pure (gs.map (·, none))
          return (h, ← gs.mapM fun (g, note) => return (← tidyGoal g, note))
        return (Failure.goals halves, false))
      (fun e => return (.error e.toMessageData, e.isMaxHeartbeat))
    outOfTime := runtime
    match r with
    | .goals halves => if halves.any (!·.2.isEmpty) then fails := fails.push (f, r)
    | .error _ => fails := fails.push (f, r)
  -- printing the goals takes heartbeats, of which a proof that timed out has none left
  let results ← if ratsol.vc.jsonReport.get (← getOptions) then
      withCurrHeartbeats <| goals.mapM fun (f, _) =>
        functionJson c f ((fails.find? (·.1.signature == f.signature)).map (·.2))
          (skipped.any (·.signature == f.signature))
    else pure []
  unless fails.isEmpty do
    let msg := openReport code c fails skipped
    unless outOfTime do
      results.forM (logInfo ·.compress)
      throwError msg
    -- Out of heartbeats, an error thrown here would be lost: the elaboration that follows the
    -- tactic runs out too, and its timeout is reported instead. So the report is logged as an
    -- error, which fails the declaration all the same, and the goal is admitted as it was before
    -- the tactic, so that no partial proof is left for the kernel to check.
    let named := MessageData.withNamingContext
      { currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls } msg
    let text ← withCurrHeartbeats do (← addMessageContext named).toString
    s.restore
    results.forM (logInfo ·.compress)
    logError text
    withCurrHeartbeats g.admit
    setGoals rest
    return
  results.forM (logInfo ·.compress)
  setGoals rest

/-- Proves `Meets interface code text` by symbolic execution: `meets_goals`, then each function's
    statement by `vc_loop`, half by half. If goals are left open, fails with a report that names,
    for each function, the half that is not proved and the paths through the code on which it is
    not (`openReport`). If the proof of a function stops with an error, the report gives it; if it
    runs out of heartbeats, the functions after it are not tried and the report names them, and the
    report is logged as an error rather than thrown. With `ratsol.vc.solver`, each goal left open is
    first given to `vc_solver` (`trySolver`), and the report gives why it did not close those it
    leaves. Importing the solver does not change the steps: they run with the default simp set of
    a file without lean-smt (`withoutSmtSimpSet`). -/
elab "vc_meets" : tactic => do
  let sets ← withoutSmtSimpSet
  if let some sets := sets then
    -- In a declaration elaborated in parallel with the rest of the file (`Elab.async`), the
    -- default simp set is the file's and cannot be changed here: the steps would run with
    -- lean-smt's lemmas and could leave open goals they otherwise close.
    if (← getEnv).asyncPrefix?.isSome then
      throwError "vc_meets: with lean-smt imported (Ratsol.VC.Solver), the proof must not be \
        elaborated in parallel, so that its steps run without lean-smt's simp lemmas: put \
        `set_option Elab.async false in` before the declaration"
    setSimpSet sets.steps
  try vcMeetsCore sets finally
    if let some sets := sets then setSimpSet sets.full

end Ratsol.VC
