import Ratsol.Spec.Deployment
import Ratsol.VC.ConstructorArgs
import Ratsol.VC.Meets
import Ratsol.Yul.Elab

/-!
# `vc_deployment`: a deployment establishes the invariant

`vc_deployment` proves `DeploymentEstablishes interface params yul creation runtime text`, with
nothing written for the contract:

1. It reads the creation code (`yul_creation%`) and the data objects from `solc`'s output with the
   compiled code. The kernel checks both, each in a theorem of its own: that `readCreation` gives
   this code, and that `solcObjects` gives these objects, in the parts of `solcObjects_eq` and
   `creationObjects_eq`.
2. It proves the two parts of the statement about that deployment by symbolic execution (`vc_loop`),
   for any caller, any `msg.value` and any arguments of the types `params`: every deployment ends
   normally or reverts, and one that ends normally leaves a storage in which the invariant holds,
   with the ghost variables at their initial values (`establishes_goal`). The check that a
   constructor is not payable is an `if` like any other: `vc_loop` splits on it.

The code runs from the empty storage. Every slot reads 0 there, and so does the sum of every mapping
(`mappingSum_empty`), which is given to `vc_loop` for the mappings the invariant sums. The builtins
only creation code uses are given to it as equations too (`creationFacts`).

The constructor's arguments are `arg0`, `arg1`, … in the goals. The code reads them from its own
bytes, which follow the creation bytecode: `codecopy` puts them in memory and `mload` reads them.
`argFacts` (`Ratsol.VC.ConstructorArgs`) gives `vc_loop` those steps as equations, and the bytes
themselves become a variable, so nothing in the proof looks inside the bytecode. A goal left open in
the middle of the execution shows them as `codeBytes`. The slot of a mapping entry that the code
writes is computed in front of the arguments in memory; the sum of the mapping after the write
follows from the one before it, as in `vc_meets` (`vc_sum_facts`).

If the statement is about any address of the contract, that is `self` in the goals. The invariant may read
immutables: `setimmutable` records their values, and the invariant is about the last ones.

If goals are left open, `vc_deployment` fails and shows them, by part of the statement. An invariant
that is false after the deployment leaves such a goal, and so does creation code that does not end
within the interpreter's fuel.

With the option `ratsol.vc.jsonReport` set, `vc_deployment` also logs, as information, one JSON
object, as `vc_meets` does for each function: `{"ratsol": "deployment", "status": ..., "open":
[{"requirement": ..., "goals": [...]}, ...], "error": ...}`. The status is `proved` or `open`; `open`
gives the goals left open, by part of the statement, and `error` the error the proof stopped with,
or `null`.

With lean-smt imported (by `Ratsol.VC.Solver`), the proof runs with the default simp set of a file
without it, as the steps of `vc_meets` do (`withoutSmtSimpSet`). The solver itself is not tried.
-/

namespace Ratsol.VC

open Lean Meta Elab Tactic
open EvmYul EvmYul.Yul Ratsol.Yul Ratsol.Spec

/-! ## Facts about creation code -/

/-- `datasize(name)` and `dataoffset(name)` look the name up in the data objects. -/
theorem dataObjectOp_apply (field : DataObject → UInt256) (s : Yul.State) (name : UInt256) :
    dataObjectOp field s [name]
      = match s.executionEnv.dataObjects.find? (fun d => decide (d.name = name)) with
        | some d => .ok (s, some (field d))
        | none => .error .InvalidArguments := rfl

/-- `codecopy(a, b, c)` and `datacopy(a, b, c)` change the shared state by `op`. -/
theorem ternaryCopyOp_apply
    (op : SharedState .Yul → UInt256 → UInt256 → UInt256 → SharedState .Yul) (s : Yul.State)
    (a b c : UInt256) :
    ternaryCopyOp op s [a, b, c] = .ok (s.setSharedState (op s.toSharedState a b c), none) := rfl

/-- `codecopy` and `datacopy` write bytes of the code to memory. -/
theorem yulCodeCopy_apply (s : SharedState .Yul) (mstart cstart size : UInt256) :
    s.yulCodeCopy mstart cstart size
      = { s with
          memory := s.executionEnv.codeBytes.write cstart.toNat s.memory mstart.toNat size.toNat
          activeWords :=
            .ofNat (MachineState.M s.activeWords.toNat mstart.toNat size.toNat) } := rfl

/-- The lookup of a data object, one object at a time. -/
theorem find?_dataObject (p : DataObject → Bool) (d : DataObject) (ds : List DataObject) :
    (d :: ds).find? p = match p d with
      | true => some d
      | false => ds.find? p := List.find?_cons

/-- The equations of the builtins only creation code uses. -/
def creationFacts : List Name :=
  [``dataObjectOp_apply, ``ternaryCopyOp_apply, ``yulCodeCopy_apply, ``find?_dataObject]

/-- In the empty storage, the sum of a mapping is 0. -/
theorem mappingSum_empty (p : Nat) : Ratsol.Ghost.mappingSum (slotWord ∅) p = 0 :=
  Ratsol.Ghost.mappingSum_eq_zero fun _ _ => rfl

/-! ## The deployment, read from `solc`'s output -/

private unsafe def evalExceptImpl (α : Type) (ty e : Expr) : MetaM (Except String α) :=
  evalExpr (Except String α) (mkApp2 (mkConst ``Except [0, 0]) (mkConst ``String) ty) e

/-- The value of `e : Except String α`, computed by the compiled code; `ty` is `α` as a term. -/
@[implemented_by evalExceptImpl]
private opaque evalExcept (α : Type) (ty e : Expr) : MetaM (Except String α)

/-- The value of `e`, or its error as the tactic's. -/
private def evalOk (α : Type) (ty e : Expr) : MetaM α := do
  match ← evalExcept α ty e with
  | .ok a => return a
  | .error msg => throwError "vc_deployment: {msg}"

/-- A theorem `lhs = rhs` that the kernel checks by evaluating both sides (as `kernel_rfl` does). -/
private def evalTheorem (lhs rhs : Expr) : MetaM Expr := do
  return mkConst (← mkAuxLemma [] (← mkEq lhs rhs) (← mkEqRefl lhs))

/-- `Except.ok e`, in `Except String _`. -/
private def mkOk (e : Expr) : MetaM Expr := do
  return mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``String) (← inferType e) e

private def mkWord (n : Nat) : Expr := mkApp (mkConst ``UInt256.ofNat) (mkNatLit n)

/-- A proof that `readCreation yul` gives the creation code in `yul`, which is defined as a new
    constant, so that `add_code_eqns` finds it. -/
private def readCreationTheorem (yul : Expr) : TermElabM Expr := do
  -- an error in the text is this tactic's error, not a logged one and a term with `sorry`
  let value ← instantiateMVars (← Term.withoutErrToSorry <| Term.withSynthesize do
    Term.elabTerm (← `(yul_creation% $(← Term.exprToSyntax yul))) none)
  let name ← mkAuxDeclName `creationCode
  addDecl (.defnDecl (← mkDefinitionValInferringUnsafe name [] (mkConst ``Ast.YulContract) value
    .abbrev))
  evalTheorem (mkApp (mkConst ``readCreation) yul) (← mkOk (mkConst name))

/-- A proof that `solcObjects yul creation runtime` gives the data objects of the creation code,
    with every number a literal; the size of `creation`, and a proof of it. -/
private def solcObjectsTheorem (yul creation runtime : Expr) : MetaM (Expr × Nat × Expr) := do
  let str := mkConst ``String
  let objects ← evalOk (List DataObject) (← mkAppM ``List #[mkConst ``DataObject])
    (mkApp3 (mkConst ``solcObjects) yul creation runtime)
  let [c, r] := objects | throwError "vc_deployment: expected two data objects"
  let names := mkApp (mkConst ``objectNames) yul
  let (cName, rName) ← evalOk (String × String) (← mkAppM ``Prod #[str, str]) names
  let hnames ← evalTheorem names (← mkOk (← mkAppM ``Prod.mk #[toExpr cName, toExpr rName]))
  let word (name : String) (d : DataObject) : MetaM Expr := do
    evalTheorem (mkApp (mkConst ``nameWord) (toExpr name)) (mkWord d.name.toNat)
  let sizeOf (bytes : Expr) (n : Nat) : MetaM Expr := do
    evalTheorem (← mkAppM ``ByteArray.size #[bytes]) (mkNatLit n)
  let size := c.size.toNat
  let offset := r.offset.toNat
  let runtimeSize := r.size.toNat
  let hoffset ← evalTheorem (← mkAppM ``HAdd.hAdd #[mkNatLit offset, mkNatLit runtimeSize])
    (mkNatLit size)
  let hextract ← evalTheorem
    (← mkAppM ``ByteArray.extract #[creation, mkNatLit offset, mkNatLit size]) runtime
  let hsize ← sizeOf creation size
  let hne ← mkDecideProof (← mkAppM ``Ne #[mkWord c.name.toNat, mkWord r.name.toNat])
  let hcreation ← mkAppM ``creationObjects_eq #[← word cName c, ← word rName r, hne,
    hsize, ← sizeOf runtime runtimeSize, hoffset, hextract]
  return (← mkAppM ``solcObjects_eq #[hnames, hcreation], size, hsize)

/-! ## The proof -/

/-- The slots of the mappings that `e` sums. -/
private def summedSlots (e : Expr) : MetaM (Array Nat) := do
  let found ← IO.mkRef (#[] : Array Nat)
  e.forEach fun t => do
    if t.isAppOfArity ``Ratsol.Ghost.mappingSum 2 then
      if let some p := (t.getArg! 1).nat? then
        unless (← found.get).contains p do found.modify (·.push p)
  found.get

/-- The ABI word of the argument `x` of type `t`, in the form `SolType.encode` has in the goal once
    it is unfolded: `x`, or a power of two, as one literal, times `x` for a `bytesN` shorter than a
    word, or the sign extension of `x` for an `intN` shorter than a word. -/
private def argWord (t x : Expr) : MetaM Expr := do
  let t ← whnfR t
  if let some bits := t.app1? ``Ratsol.Abi.SolType.int then
    let some bits ← getNatValue? (← instantiateMVars bits) | return x
    if bits ≥ 256 then return x
    return ← mkAppM ``Ratsol.Abi.signExtend #[mkNatLit bits, x]
  let_expr Ratsol.Abi.SolType.fixedBytes n := t | return x
  let some n ← getNatValue? (← instantiateMVars n) | return x
  if n ≥ 32 then return x
  mkAppM ``HMul.hMul #[mkNatLit (2 ^ (8 * (32 - n))), x]

set_option hygiene false in
/-- Runs the deployment in the main goal, a statement about any `caller`, `value` and constructor
    arguments of the types `types`, and returns the goals left open, made easier to read. `hsize`
    proves that the creation bytecode `creation` has `size` bytes. The facts given to `vc_loop` are
    not shown in the goals. -/
private def runDeployment (creation : Expr) (size : Nat) (hsize : Expr) (types : Array Expr) :
    TacticM (List MVarId) := do
  let arity := types.size
  evalTactic (← `(tactic| intro caller value))
  evalTactic (← `(tactic| obtain ⟨value, hvalue, rfl⟩ := Ratsol.UInt256.exists_ofNat value))
  let (args, g) ← (← getMainGoal).introN (2 * arity) <| (List.range arity).flatMap fun i =>
    [Name.mkSimple s!"arg{i}", Name.mkSimple s!"harg{i}"]
  replaceMainGoal [g]
  let words ← (← getMainGoal).withContext <| (Array.range arity).mapM fun i =>
    argWord types[i]! (mkFVar args[2 * i]!)
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [Ratsol.Yul.callReverted, Ratsol.Yul.storageAfter, Ratsol.Yul.immutablesAfter, EvmYul.Yul.callDispatcher,
    Ratsol.Yul.deployStateWith]))
  evalTactic (← `(tactic| add_code_eqns))
  let g ← getMainGoal
  let sums ← summedSlots (← instantiateMVars (← g.getType))
  let argList ← mkListLit (mkConst ``Nat) words.toList
  let facts := creationFacts.toArray.map (mkConst ·) ++
    (sums.map fun p => mkApp (mkConst ``mappingSum_empty) (mkNatLit p)) ++
    (← g.withContext <| argFacts creation argList words size hsize)
  let bytesName := `codeBytes
  let mut g := g
  let mut names := #[bytesName]
  for pf in facts do
    let name ← mkFreshUserName `hcreation
    let (_, g') ← (← g.assert name (← inferType pf) pf).intro1P
    g := g'
    names := names.push name
  -- the code's bytes become a variable, about which only the facts say anything
  let hyps ← g.withContext <| names.filterMapM fun name =>
    return ((← getLCtx).findFromUserName? name).map (·.fvarId)
  let bytes ← g.withContext <|
    mkAppM ``HAppend.hAppend #[creation, mkApp (mkConst ``Ratsol.Yul.abiWords) argList]
  let (_, _, g') ← g.withContext <| g.generalizeHyp #[{ expr := bytes, xName? := bytesName }] hyps
  setGoals [g']
  evalTactic (← `(tactic| vc_loop))
  (← getGoals).mapM fun g => do
    let g ← g.withContext do
      let mut g := g
      -- the last first: the facts depend on the bytes
      for d in (← getLCtx).decls.toArray.filterMap id |>.reverse do
        if names.contains d.userName then g ← g.tryClear d.fvarId
      return g
    tidyGoal g

/-- The types of the constructor's parameters `params`, a list, and a proof that each is a value
    type, which the statement asks for. -/
private def checkParams (params : Expr) : MetaM (Array Expr × Expr) := do
  let some types ← getListLit? (← whnfR params)
    | throwError "vc_deployment: the constructor's parameters are not a list of types:\
        {indentExpr params}"
  let isParam (t : Expr) : MetaM Expr := do
    mkAppM ``And #[← mkAppM ``Ratsol.Abi.SolType.IsValue #[t],
      ← mkAppM ``Ratsol.Abi.SolType.WellFormed #[t]]
  for t in types do
    unless (← whnfD (← mkDecide (← isParam t))).isConstOf ``true do
      throwError "vc_deployment: a constructor's parameter must have a supported value \
        type:{indentExpr t}"
  let all ← withLocalDeclD `t (mkConst ``Ratsol.Abi.SolType) fun t => do
    let mem ← mkAppM ``Membership.mem #[params, t]
    mkForallFVars #[t] (← mkArrow mem (← isParam t))
  return (types, ← mkDecideProof all)

/-- Replaces the main goal `forallSelf any k` by `k` of the address it is about: any address, `self`, or
    `contractAddr`. -/
private def introSelf : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let_expr Ratsol.Spec.forallSelf any k := ← instantiateMVars (← g.getType)
      | throwError "vc_deployment: unexpected statement"
    if (← whnfD any).isConstOf ``true then
      let all ← withLocalDeclD `self (mkConst ``AccountAddress) fun self =>
        mkForallFVars #[self] (k.beta #[self])
      let (_, g) ← (← g.replaceTargetDefEq all).intro `self
      replaceMainGoal [g]
    else
      replaceMainGoal [← g.replaceTargetDefEq (k.beta #[mkConst ``contractAddr])]

set_option hygiene false in
/-- Proves `g`, a goal `DeploymentEstablishes interface params yul creation runtime text`, or returns
    the goals left open, with the part of the statement they belong to; `g` is then not assigned. -/
private def proveDeployment (g : MVarId) : TacticM (List (String × List MVarId)) := g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let_expr Ratsol.Spec.DeploymentEstablishes i params yul creation runtime text := ty
    | throwError "the goal is not \
        `DeploymentEstablishes interface params yul creation runtime text`:{indentExpr ty}"
  let (types, hparams) ← checkParams params
  for e in [yul, creation, runtime] do
    if e.hasFVar || e.hasMVar then
      throwError "solc's output must not depend on local variables:{indentExpr e}"
  let hcode ← readCreationTheorem yul
  let (hobjects, size, hsize) ← solcObjectsTheorem yul creation runtime
  let run := runDeployment creation size hsize types
  let pf ← mkAppOptM ``deploymentEstablishes_of
    #[i, params, yul, creation, runtime, text, none, none, hcode, hobjects, hparams]
  let .forallE _ endsTy (.forallE _ establishesTy _ _) _ ← whnfR (← inferType pf)
    | throwError "vc_deployment: unexpected statement"
  let ends ← mkFreshExprSyntheticOpaqueMVar endsTy
  let establishes ← mkFreshExprSyntheticOpaqueMVar establishesTy
  setGoals [ends.mvarId!]
  introSelf
  evalTactic (← `(tactic| simp only [Ratsol.Spec.EndsOrReverts, Ratsol.Spec.forallArgs,
    Ratsol.Abi.encodeArgs_nil, Ratsol.Abi.encodeArgs_cons, Ratsol.Abi.SolType.encode,
    Nat.reduceSub, Nat.reduceMul, Nat.reducePow, Nat.one_mul]))
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [Ratsol.Abi.SolType.bound]))
  let endsOpen ← run
  setGoals [establishes.mvarId!]
  introSelf
  evalTactic (← `(tactic| establishes_goal))
  let establishesOpen ← do
    if (← getGoals).isEmpty then pure [] else
    let ty ← whnfR (← getMainTarget)
    if ty.isArrow && isSlotsHyp ty.bindingDomain! then
      evalTactic (← `(tactic| intro hinj))
      let ty ← withMainContext do whnfR (← getMainTarget)
      if ty.isArrow && isMembersHyp ty.bindingDomain! then
        evalTactic (← `(tactic| intro hmembers))
    run
  let opens := [("every deployment must end normally or revert", endsOpen),
    ("a deployment that ends normally must leave the invariant true", establishesOpen)].filter
      (!·.2.isEmpty)
  if opens.isEmpty then
    g.assign (mkApp2 pf (← instantiateMVars ends) (← instantiateMVars establishes))
  return opens

/-- The report of `vc_deployment` on the goals it left open, by part of the statement. -/
private def openDeploymentReport (opens : List (String × List MVarId)) : MessageData := Id.run do
  let mut msg := m!"vc_deployment: could not prove that the deployment establishes the invariant."
  for (part, gs) in opens do
    let n := if gs.length == 1 then "1 goal" else s!"{gs.length} goals"
    msg := msg ++ m!"\n\n{part}; {n} left open:"
    for g in gs do msg := msg ++ m!"\n{MessageData.ofGoal g}"
  return msg

/-- The result of `vc_deployment`, for `ratsol.vc.jsonReport`: `proved` if there is neither an open
    goal nor an error, `open` otherwise. -/
private def deploymentJson (opens : List (String × List MVarId)) (error : Option String) :
    MetaM Json := do
  let halves ← opens.mapM fun (part, gs) => do
    let goals ← gs.mapM fun g => return Json.str (toString (← ppGoal g))
    return Json.mkObj [("requirement", part), ("goals", Json.arr goals.toArray)]
  return Json.mkObj [("ratsol", "deployment"),
    ("status", if opens.isEmpty && error.isNone then "proved" else "open"),
    ("open", Json.arr halves.toArray), ("error", (error.map Json.str).getD Json.null)]

/-- The steps of `vc_deployment`. -/
private def vcDeploymentCore : TacticM Unit := do
  let g :: rest ← getGoals | throwError "no goals to be proved"
  let s ← saveState
  let report (opens : List (String × List MVarId)) (error : Option String) : TacticM Unit := do
    if ratsol.vc.jsonReport.get (← getOptions) then
      logInfo (← deploymentJson opens error).compress
  -- a timeout or a deep recursion is a runtime exception, which `try` does not catch
  let opens? ← tryCatchRuntimeEx (some <$> proveDeployment g) fun e => withCurrHeartbeats do
    let text ← (← addMessageContext e.toMessageData).toString
    unless e.isMaxHeartbeat do
      report [] text
      throw e
    -- Out of heartbeats, an error thrown here would be lost, and the report with it: see `vc_meets`.
    s.restore
    report [] text
    logError m!"vc_deployment: the proof ran out of heartbeats (see `maxHeartbeats`):\n{text}"
    g.admit
    return none
  if let some opens := opens? then
    -- printing the goals takes heartbeats, of which the proof may have left few
    withCurrHeartbeats <| report opens none
    unless opens.isEmpty do throwError openDeploymentReport opens
  setGoals rest

/-- Proves `DeploymentEstablishes interface params yul creation runtime text` by symbolic execution
    of the creation code (see the module docstring). If goals are left open, fails and shows them,
    with the part of the statement they belong to. If the proof runs out of heartbeats, that is logged
    as an error rather than thrown, as `vc_meets` does. Importing the solver does not change the
    steps: they run with the default simp set of a file without lean-smt. -/
elab "vc_deployment" : tactic => do
  let some sets ← withoutSmtSimpSet | vcDeploymentCore
  -- as in `vc_meets`: a declaration elaborated in parallel cannot change the default simp set
  if (← getEnv).asyncPrefix?.isSome then
    throwError "vc_deployment: with lean-smt imported (Ratsol.VC.Solver), the proof must not be \
      elaborated in parallel, so that its steps run without lean-smt's simp lemmas: put \
      `set_option Elab.async false in` before the declaration"
  setSimpSet sets.steps
  try vcDeploymentCore finally setSimpSet sets.full

end Ratsol.VC
