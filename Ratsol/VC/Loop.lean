import Ratsol.VC.Code
import Ratsol.VC.Fields
import Ratsol.VC.Step
import Ratsol.VC.Mapping
import Ratsol.VC.Sum

/-!
# `vc_loop`: execute, split, close

`vc_loop` proves a goal about a call by alternating `vc_simp` steps and case splits:

1. Run `vc_simp`, with the propositions of the local context (the code equations, the hypotheses of
   the statement and the conditions of the splits so far) as rewrite rules, and with the mapping
   lemmas of each collision freedom hypothesis (`mappingArgs`). It executes until the call ends or an
   `if` whose condition it cannot decide.
2. If the goal still has such an `if` on condition `c`, try to decide `c` from the context with
   `vc_leaf`: if `c` or `¬c` follows, add it as a hypothesis and go on with one goal. Otherwise split
   the goal on `c` and go on with each case.
3. When no `if` is left, close the goal with `vc_leaf`: arithmetic with `vc_omega`, after the bitwise
   and word lemmas, the mapping lemmas (`vc_mapping_simp`) and a case split on each `if` left in a
   hypothesis, such as a specification's `c ? a : b` (`vc_split_hyp_ifs`). A returned value that the
   statement asks for (`∃ res < bound, the call returns res ∧ …`, or without `∧ …` when the function
   has no `ensures`) is the word the call returned (`exists_returned_word`,
   `exists_returned_word_only`), or, for a `bytesN`, the bytes at the high end of that word
   (`exists_returned_scaled_word`), or, for an `intN`, the low bits of that word, which must be their
   sign extension (`exists_returned_signed_word`). A goal with no variable left, such as revert data
   compared with the bytes a statement expects, is decided (`vc_decide`).

A path has at most 40 steps (a decided condition or a split each). Goals that `vc_loop` cannot close are left open, so the
proof fails with them as unsolved goals.
-/

namespace Ratsol.VC

open Lean Meta Elab Tactic

/-- Is `n` the name of a fact about the path rather than about the call's values: the clause
    (`hrequires`, `hreverts_if`, `hnot_reverts_if`) or a branch condition (`vc_0`, `vc_1`, …)? -/
def isPathFact (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "vc_" || ["hrequires", "hreverts_if", "hnot_reverts_if"].contains s

/-- Clears the facts about the path (`isPathFact`), keeping the bounds of the call's values. -/
elab "clear_path_facts" : tactic => liftMetaTactic fun g => g.withContext do
  let mut g := g
  for d in ← getLCtx do
    if !d.isImplementationDetail && isPathFact d.userName then g ← g.tryClear d.fvarId
  return [g]

/-- The discharger of `vc_leaf`'s rewrites of the goal. -/
syntax "vc_disch" : tactic
macro_rules | `(tactic| vc_disch) => `(tactic| first | decide | vc_omega | simp)

/-- The discharger of `vc_leaf`'s rewrites of the hypotheses: as `vc_disch`, but arithmetic only from
    the bounds of the call's values. With the facts about the path, a side condition such as
    `a + b < 2 ^ 256` of `Nat.mod_eq_of_lt` could follow from the very hypothesis being rewritten
    (`¬(a + b) % 2 ^ 256 < a`), and the rewrite would lose what that hypothesis says. -/
syntax "vc_hyp_disch" : tactic
macro_rules | `(tactic| vc_hyp_disch) => `(tactic|
  first | decide | (clear_path_facts; vc_omega) | simp)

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

/-- `exists_returned_word` for a statement with no `ensures`: only the bound is left. -/
theorem exists_returned_word_only (v : EvmYul.UInt256) (B : Nat) (hB : B ≤ 2 ^ 256) :
    (∃ res, res < B ∧ v.toByteArray = (EvmYul.UInt256.ofNat res).toByteArray) ↔ v.toNat < B := by
  have := exists_returned_word v B hB fun _ => True
  simpa only [and_true] using this

/-- `exists_returned_word` for a `bytesN`, whose word is `K` times its value: the only candidate is
    the word divided by `K`, and `K` must divide it (the bytes after the `N` are 0). -/
theorem exists_returned_scaled_word (v : EvmYul.UInt256) (K B : Nat) (hK : 0 < K)
    (hB : K * B ≤ 2 ^ 256) (Q : Nat → Prop) :
    (∃ res, res < B ∧ v.toByteArray = (EvmYul.UInt256.ofNat (K * res)).toByteArray ∧ Q res)
      ↔ v.toNat % K = 0 ∧ v.toNat / K < B ∧ Q (v.toNat / K) := by
  constructor
  · rintro ⟨res, hr, he, hq⟩
    obtain rfl := Ratsol.Yul.toByteArray_inj.1 he
    rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left hr hK) hB), Nat.mul_mod_right, Nat.mul_div_cancel_left _ hK]
    exact ⟨rfl, hr, hq⟩
  · rintro ⟨hd, hr, hq⟩
    refine ⟨v.toNat / K, hr, ?_, hq⟩
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd), Ratsol.UInt256.ofNat_toNat]

/-- `exists_returned_scaled_word` for a statement with no `ensures`. -/
theorem exists_returned_scaled_word_only (v : EvmYul.UInt256) (K B : Nat) (hK : 0 < K)
    (hB : K * B ≤ 2 ^ 256) :
    (∃ res, res < B ∧ v.toByteArray = (EvmYul.UInt256.ofNat (K * res)).toByteArray)
      ↔ v.toNat % K = 0 ∧ v.toNat / K < B := by
  have := exists_returned_scaled_word v K B hK hB fun _ => True
  simpa only [and_true] using this

/-- `exists_returned_word` for an `intN` with `N = bits`, whose word is the sign extension of its
    value: the only candidate is the low `bits` bits of the word. -/
theorem exists_returned_signed_word (v : EvmYul.UInt256) (bits B : Nat) (hB : B = 2 ^ bits)
    (hbits : bits ≤ 256) (Q : Nat → Prop) :
    (∃ res, res < B ∧
        v.toByteArray = (EvmYul.UInt256.ofNat (Ratsol.Abi.signExtend bits res)).toByteArray ∧ Q res)
      ↔ Ratsol.Abi.signExtend bits (v.toNat % B) = v.toNat ∧ Q (v.toNat % B) := by
  subst hB
  have hle : 2 ^ bits ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) hbits
  have hword (x : Nat) (hx : x < 2 ^ bits) : Ratsol.Abi.signExtend bits x < 2 ^ 256 := by
    unfold Ratsol.Abi.signExtend; split <;> omega
  constructor
  · rintro ⟨res, hr, he, hq⟩
    obtain rfl := Ratsol.Yul.toByteArray_inj.1 he
    rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (hword res hr)]
    have : Ratsol.Abi.signExtend bits res % 2 ^ bits = res := by
      unfold Ratsol.Abi.signExtend
      split
      · exact Nat.mod_eq_of_lt hr
      · obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 2 hbits
        rw [show res + (2 ^ 256 - 2 ^ bits) = res + 2 ^ bits * (k - 1) by
          rw [Nat.mul_sub, ← hk, Nat.mul_one], Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    rw [this]
    exact ⟨rfl, hq⟩
  · rintro ⟨he, hq⟩
    exact ⟨_, Nat.mod_lt _ (Nat.two_pow_pos _), by rw [he, Ratsol.UInt256.ofNat_toNat], hq⟩

/-- `exists_returned_signed_word` for a statement with no `ensures`. -/
theorem exists_returned_signed_word_only (v : EvmYul.UInt256) (bits B : Nat) (hB : B = 2 ^ bits)
    (hbits : bits ≤ 256) :
    (∃ res, res < B ∧
        v.toByteArray = (EvmYul.UInt256.ofNat (Ratsol.Abi.signExtend bits res)).toByteArray)
      ↔ Ratsol.Abi.signExtend bits (v.toNat % B) = v.toNat := by
  have := exists_returned_signed_word v bits B hB hbits fun _ => True
  simpa only [and_true] using this

/-- Addresses are equal when their numbers are. A statement compares addresses (`caller ≠ owner`,
    the owner stored after a call), and the code compares their numbers. -/
theorem addr_eq_iff (a b : EvmYul.AccountAddress) : a = b ↔ a.val = b.val := Fin.ext_iff

/-- The condition of the first `if` in `e` that does not depend on a bound variable. -/
partial def findIteCond (e : Expr) : Option Expr :=
  if e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars then some (e.getArg! 1)
  else match e with
    | .app f a => (findIteCond f).orElse fun _ => findIteCond a
    | .lam _ t b _ | .forallE _ t b _ => (findIteCond t).orElse fun _ => findIteCond b
    | .letE _ t v b _ => ((findIteCond t).orElse fun _ => findIteCond v).orElse fun _ => findIteCond b
    | .mdata _ b | .proj _ _ b => findIteCond b
    | _ => none

/-- Splits the main goal on the condition of each `if` in a hypothesis (other than the code
    equations), and simplifies the hypothesis in each case, until no such `if` is left or `fuel`
    splits are made. A specification's conditional expression (`c ? a : b`) becomes such an `if`, and
    `vc_omega` does not see inside one. A case whose hypothesis becomes `¬True`, such as
    `¬(if f = 0 then w else v) = w` when `f = 0`, is closed, and so is one where it compares two
    different word literals, such as `ofNat 1 = ofNat 0` from `solc`'s check that a `bool` argument
    is clean. -/
partial def splitHypIfs (fuel : Nat) : TacticM Unit := do
  if fuel = 0 then return
  let g ← getMainGoal
  let found ← g.withContext do
    let lctx ← getLCtx
    for d in lctx do
      if d.isImplementationDetail then continue
      -- by name below: a hypothesis shadowed by a later one of the same name is not reachable
      if (lctx.findFromUserName? d.userName).map (·.fvarId) != some d.fvarId then continue
      let ty ← instantiateMVars d.type
      unless ← isProp ty do continue
      if isCodeEqn ty then continue
      if let some c := findIteCond ty then return some (d.userName, c)
    return none
  let some (h, c) := found | return
  let (a, b) ← g.byCases c `vc_if
  let mut rest := []
  for (g, thm) in [(a.mvarId, ``ite_eq_left), (b.mvarId, ``ite_eq_right)] do
    setGoals [g]
    let pf ← `(($(mkIdent thm) $(mkIdent `vc_if)))
    evalTactic (← `(tactic| simp only [$pf:term, not_true_eq_false, not_false_eq_true,
      Ratsol.UInt256.ofNat_eq_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff]
      at $(mkIdent h):ident))
    if (← getGoals).isEmpty then continue
    splitHypIfs (fuel - 1)
    rest := rest ++ (← getGoals)
  setGoals rest

/-- Splits on the `if`s in the hypotheses (`splitHypIfs`), at most 8 deep. -/
elab "vc_split_hyp_ifs" : tactic => do
  if (← getGoals).isEmpty then return
  splitHypIfs 8

/-- Decides a goal that mentions no variable, such as revert data compared with the data a
    statement expects (`errorData (utf8 "…")`, `panicData panicOverflow`), once both are bytes. Fails
    at once on any other goal, where `decide` could only get stuck on a variable, and on one that
    mentions the sum of a mapping, where it would add up `2 ^ 160` values: after a deployment, whose
    storage starts empty, such a goal may have no variable left. Nor does it try a goal with an `∃`,
    the returned value of a function that returns a constant: `decide` would try the values one by one,
    and the lemmas of `vc_leaf` give the value. -/
elab "vc_decide" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  if t.hasFVar || t.hasMVar then throwError "vc_decide: the goal mentions a variable"
  if (t.find? (·.isConstOf ``Ratsol.Ghost.mappingSum)).isSome then
    throwError "vc_decide: the goal mentions the sum of a mapping"
  if (t.find? (·.isConstOf ``Exists)).isSome then
    throwError "vc_decide: the goal asks for a value"
  evalTactic (← `(tactic| decide))

/-- Replaces a variable by another one that a hypothesis says is equal, as on the path of a transfer
    from an account to itself: `vc_omega` compares what is stored at `m[from]` and at `m[to]` as they
    are written. A condition that a split decided may still be a double negation. -/
elab "vc_subst_vars" : tactic => do
  if (← getGoals).isEmpty then return
  liftMetaTactic fun g => do
    let mut g := g
    -- each step removes a variable
    for _ in [0:8] do
      let next? ← g.withContext do
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let mut ty ← instantiateMVars d.type
          let mut pf := d.toExpr
          if let some p := ty.not?.bind (·.not?) then
            ty := p
            pf ← mkAppM ``Classical.byContradiction #[pf]
          let some (_, a, b) := ty.eq? | continue
          unless a.isFVar && b.isFVar && a != b do continue
          let (h, g') ← (← g.assert `vc_same ty pf).intro1P
          return (← observing? (subst g' h))
        return none
      let some g' := next? | break
      g := g'
    return [g]

/-- Closes a goal with no execution left: the goal is already closed, is decided as a closed term
    (`vc_decide`), or follows by arithmetic once words are numbers, masks are arithmetic,
    fields are read from the word they were written to (`readDiv`, `readMod`), addresses are compared by
    their numbers (`addr_eq_iff`), equal variables are made one (`vc_subst_vars`), mapping slots are
    compared by their keys (`vc_mapping_simp`, `vc_split_nested`) and the `if`s of the hypotheses are
    split. The hypotheses are rewritten with `vc_hyp_disch`, the goal then with `vc_disch`, which
    compares two words by their values where a statement compares their bytes (`toByteArray_inj`: the
    returned word and the one `ensures` fixes, as in `result == 0`), and drops the `True` and `False`
    that the rewrites leave in it (`vc_omega` does not read `¬True ↔ p`). Like `vc_simp`, its
    rewrites keep a proof step for `rfl` lemmas such as `toNat_ofNat`, so the kernel does not have to
    unfold arithmetic. -/
syntax "vc_leaf" : tactic
macro_rules | `(tactic| vc_leaf) => `(tactic| first
  | done
  | vc_decide
  | (clear_code_eqns
     vc_sum_facts
     first
     | (simp (config := { implicitDefEqProofs := false }) (disch := vc_hyp_disch) only
         [Ratsol.VC.exists_returned_word, Ratsol.VC.exists_returned_word_only,
         Ratsol.VC.exists_returned_scaled_word, Ratsol.VC.exists_returned_scaled_word_only,
         Ratsol.VC.exists_returned_signed_word, Ratsol.VC.exists_returned_signed_word_only,
         Ratsol.VC.signExtend_mod, Ratsol.VC.signExtend_mod_word, Ratsol.VC.signedValue_signExtend, ne_eq,
         Ratsol.VC.addr_eq_iff, Ratsol.UInt256.land_ofNat, Ratsol.VC.ofUInt256_ofNat_val,
         Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt, Ratsol.VC.orSep,
         Ratsol.VC.andMask, Ratsol.VC.readDiv, Ratsol.VC.readMod, Ratsol.VC.castDiv, Ratsol.VC.castMod,
         Nat.reducePow, Int.reducePow, Nat.reduceMul, Nat.pow_zero, Nat.div_one, Nat.mul_zero,
         Nat.mul_one, Nat.zero_mul, Ratsol.UInt256.ofNat_eq_ofNat, Option.some.injEq,
         exists_eq_left', exists_eq_left, Option.some_inj, Ratsol.Spec.slotWord_empty,
         Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_mod_of_dvd, Int.toNat_natCast, and_true,
         true_and] at *
         <;> vc_subst_vars
         <;> (try simp (config := { implicitDefEqProofs := false }) (disch := vc_disch) only
           [Ratsol.Yul.toByteArray_inj, Ratsol.UInt256.ofNat_eq_ofNat, Nat.reducePow, Nat.reduceMod,
           Nat.mod_eq_of_lt, Int.emod_eq_of_lt, eq_self_iff_true, and_true, true_and,
           not_true_eq_false, not_false_eq_true, false_iff, iff_false, true_iff, iff_true])
         <;> vc_mapping_simp <;> vc_split_nested <;> vc_split_hyp_ifs <;> vc_omega)
     | ((try simp (config := { implicitDefEqProofs := false }) only
           [Ratsol.Yul.toByteArray_inj, Ratsol.UInt256.ofNat_eq_ofNat])
         <;> vc_mapping_simp <;> vc_split_nested <;> vc_split_hyp_ifs <;> vc_omega)))

/-- The sides of the equations among the parts of the conjunction `p`. -/
partial def conjEqs (p : Expr) : List (Expr × Expr) :=
  match p.and? with
  | some (p, q) => conjEqs p ++ conjEqs q
  | none => match p.eq? with
    | some (_, l, r) => [(l, r)]
    | none => []

/-- Is one of the equations there in the other direction too? -/
def bothWays (eqs : List (Expr × Expr)) : Bool := eqs.any fun (l, r) => eqs.contains (r, l)

/-- How `runVcSimp` rewrites with a hypothesis `h`. -/
inductive HypUse where
  /-- As `simp` uses it: an equation from left to right. -/
  | asIs
  /-- As `eq_true h`, which rewrites only the proposition itself, to `True`. -/
  | itself
  /-- As `h.symm`: an equation from right to left. -/
  | reversed
  deriving BEq, Repr

/-- Is `e` a number written out, or the word of one? -/
def isLiteral (e : Expr) : Bool :=
  let e := if e.isAppOfArity ``EvmYul.UInt256.ofNat 1 then e.appArg! else e
  e.isRawNatLit || e.nat?.isSome || e.int?.isSome

/-- How to rewrite with the proof `h` of `p`: `h` itself, or the parts of a conjunction, each with its
    use.

    An equation whose right side contains its left side would loop as a rewrite from left to right; it
    rewrites only itself, as when a branch condition such as `x = x % 2 ^ 160` was decided. So does an
    implication, such as the condition of a checked signed sum: `simp` would use it to rewrite its
    conclusion, not itself, and the branch it decides would stay undecided. So does a conjunction with
    an equation in both directions, such as `a = b ∧ b = a`, which says that the entries `m[a][b]` and
    `m[b][a]` are the same: its parts would rewrite each other for ever.

    An equation with a literal on the left only, such as the `0 = w % 256` of a `switch` on a stored
    `bool`, is used from right to left: from left to right it would replace every `0` of the goal, slot
    numbers included, by `w % 256`. -/
partial def hypUses (h : Term) (p : Expr) : MetaM (Array (Term × HypUse)) := do
  if let some (_, l, r) := p.eq? then
    if isLiteral l && !isLiteral r then return #[(h, .reversed)]
    return #[(h, if (r.find? (· == l)).isSome then .itself else .asIs)]
  if p.isArrow || bothWays (conjEqs p) then return #[(h, .itself)]
  let some (p, q) := p.and? | return #[(h, .asIs)]
  return (← hypUses (← `(And.left $h)) p) ++ (← hypUses (← `(And.right $h)) q)

/-- The propositions of the local context to rewrite with, by name (a hypothesis shadowed by a later
    one of the same name is not used), and how (`hypUses`). -/
def simpHyps : MetaM (Array (Term × HypUse)) := do
  let mut out := #[]
  let lctx ← getLCtx
  for d in lctx do
    if d.isImplementationDetail then continue
    if (lctx.findFromUserName? d.userName).map (·.fvarId) != some d.fvarId then continue
    unless ← isProp d.type do continue
    out := out ++ (← hypUses (mkIdent d.userName) (← instantiateMVars d.type))
  return out

/-- `vc_simp` with the propositions of the local context and the rewrites of the collision freedom
    hypotheses (`mappingArgs`). -/
def runVcSimp : TacticM Unit := withMainContext do
  let mut args : Array Syntax := #[]
  for (h, use) in ← simpHyps do
    let t : Term ← match use with
      | .asIs => pure h
      | .itself => `(eq_true $h)
      | .reversed => `(Eq.symm $h)
    args := args.push (← `(Lean.Parser.Tactic.simpLemma| $t:term)).raw
  args := args ++ (← mappingArgs).map (·.raw)
  let sep : Syntax.TSepArray [``Lean.Parser.Tactic.simpStar, ``Lean.Parser.Tactic.simpErase,
    ``Lean.Parser.Tactic.simpLemma] "," := Syntax.TSepArray.ofElems (args.map (⟨·⟩))
  evalTactic (← `(tactic| vc_simp [$sep,*]))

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
