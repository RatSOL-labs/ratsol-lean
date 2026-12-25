import Lean.Elab.Tactic.Omega
import Ratsol.Spec.Lemmas

/-!
# `vc_omega`: `omega` that knows the bounds of words, addresses and slots

After symbolic execution, a goal about a call is arithmetic over atoms that `omega` cannot see
inside: a word's value (`x.toNat`, `x.val.val`), an address (`a.val`) and a storage slot as the
specification reads it (`slotWord σ k`). Each has a bound that the goal does not state, and without
it `omega` fails on facts such as `x.toNat % 2 ^ 256 = x.toNat`.

`vc_omega` collects these atoms from the goal and from the hypotheses, adds the bound of each
(`< 2 ^ 256`, `< 2 ^ 160` for an address, `< n` for any `Fin n` with a numeral `n`), and calls
`omega`. `proveByOmega?` does the same for a
proposition and returns the proof, for simprocs that need a side condition (`Ratsol.VC.orSep`).

`omega` takes a product of two variables, and a quotient or a remainder by a variable, as an atom,
and compares atoms as they are written. The code's `x * y / d` is on natural numbers and the
specification's on integers, so for each such term `vc_omega` also adds the equation with its normal
form (`nonlinearFacts`): the casts at the variables, and the factors of a product in one order.
It also adds the bounds of a quotient and of a remainder, and nothing else about them.
-/

namespace Ratsol.VC

open Lean Meta Elab Tactic

/-- The value of `n` if it is a numeral, or a constant defined as one (`AccountAddress.size`,
    `UInt256.size`). Nothing else is unfolded: an atom's type may be large. -/
def numeral? (n : Expr) : MetaM (Option Nat) := do
  if let some v ← evalNat n then return some v
  let .const .. := n | return none
  -- whatever the transparency of the caller, such as a `simp` discharger
  let some v ← withTransparency .default (unfoldDefinition? n) | return none
  evalNat v

/-- The bound of an atom: `slotWord σ k` and `x.toNat` are below `2 ^ 256`, and `x.val` for
    `x : Fin n` is below `n` when `numeral?` reads `n`. This covers a word's `x.val.val` and an
    address's `a.val`, whether its type is written `AccountAddress` or `Fin AccountAddress.size`. -/
def boundProof? (a : Expr) : MetaM (Option Expr) := do
  if a.isAppOfArity ``Ratsol.Spec.slotWord 2 then
    return some (mkApp2 (mkConst ``Ratsol.Spec.slotWord_lt) (a.getArg! 0) (a.getArg! 1))
  if a.isAppOfArity ``EvmYul.UInt256.toNat 1 then
    return some (mkApp (mkConst ``Ratsol.UInt256.toNat_lt) (a.getArg! 0))
  if a.isAppOfArity ``Fin.val 2 then
    let some n ← numeral? (a.getArg! 0) | return none
    return some (← mkExpectedTypeHint (← mkAppM ``Fin.isLt #[a.getArg! 1])
      (← mkAppM ``LT.lt #[a, mkNatLit n]))
  return none

/-- Is `e` a product of two terms with variables, or a quotient or a remainder by a term with a
    variable, on `Nat` or `Int`: a term `omega` takes as an atom? -/
def isNonlinear (e : Expr) : Bool :=
  -- a closed term, such as `2 ^ 256`: `omega` evaluates it
  let isNum (a : Expr) : Bool := !a.hasFVar && !a.hasMVar
  match e.getAppFnArgs with
  | (``HMul.hMul, #[.const t _, _, _, _, a, b]) =>
    (t == ``Nat || t == ``Int) && !isNum a && !isNum b
  | (``HDiv.hDiv, #[.const t _, _, _, _, _, b]) | (``HMod.hMod, #[.const t _, _, _, _, _, b]) =>
    (t == ``Nat || t == ``Int) && !isNum b
  | _ => false

/-- Does `boundProof?` have a bound for terms of the form of `e`? -/
def isBoundedAtom (e : Expr) : Bool :=
  e.isAppOfArity ``Ratsol.Spec.slotWord 2 || e.isAppOfArity ``Fin.val 2
    || e.isAppOfArity ``EvmYul.UInt256.toNat 1

/-- The atoms that have a bound (`isBoundedAtom`) and the nonlinear terms (`isNonlinear`) of the goal
    `ty` and of the propositions in the local context, outside binders. Both in one pass, in which
    shared subterms of a proposition are visited once: `vc_omega` runs very often. -/
def collectTerms (ty : Expr) : MetaM (Std.HashSet Expr × Std.HashSet Expr) := do
  let acc ← IO.mkRef ({}, {})
  let collect (e : Expr) : MetaM Unit := do
    (← instantiateMVars e).forEach' fun s => do
      unless s.hasLooseBVars do
        if isBoundedAtom s then acc.modify fun (as, ns) => (as.insert s, ns)
        else if isNonlinear s then acc.modify fun (as, ns) => (as, ns.insert s)
      return true
  collect ty
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if ← isProp d.type then collect d.type
  acc.get

/-- The bounds of `atoms`. -/
def boundFacts (atoms : Std.HashSet Expr) : MetaM (List Expr) :=
  atoms.toList.filterMapM fun a => boundProof? a

/-- The natural number that the integer `e` is the cast of, when `e` is built from casts and numerals
    with `+`, `*`, `/` and `%`: `x * (s + 1)` for `↑x * (↑s + 1)`. -/
partial def uncast? (e : Expr) : MetaM (Option Expr) := do
  let bin (op : Name) (a b : Expr) : MetaM (Option Expr) := do
    let some a ← uncast? a | return none
    let some b ← uncast? b | return none
    return some (← mkAppM op #[a, b])
  match e.getAppFnArgs with
  | (``Nat.cast, #[_, _, n]) => return some n
  | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => return some (mkNatLit n)
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => bin ``HAdd.hAdd a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) => bin ``HMul.hMul a b
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => bin ``HDiv.hDiv a b
  | (``HMod.hMod, #[_, _, _, _, a, b]) => bin ``HMod.hMod a b
  | _ => return none

theorem mod_lt_or (a b : Nat) : b = 0 ∨ a % b < b :=
  (Nat.eq_zero_or_pos b).imp_right (Nat.mod_lt a)

/-- For each of the `nonlinear` terms, as an integer, the equation with its normal form: the casts at
    the variables, and the factors of a product in one order. Two terms with the same normal form are
    then equal for `omega`. For a term on `Nat`, or on `Int` that is one (`uncast?`), also that the
    normal form is not negative, that a quotient or a remainder is at most the dividend, and that a
    remainder is below a divisor that is not 0. -/
def nonlinearFacts (nonlinear : Std.HashSet Expr) : MetaM (List Expr) := do
  if nonlinear.isEmpty then return []
  -- a term on integers that is a natural number gets the bounds too
  let mut all := nonlinear
  for t in nonlinear do
    if (← whnfR (← inferType t)).isConstOf ``Int then
      if let some n ← uncast? t then all := all.insert n
  let mut thms : SimpTheorems := {}
  for n in [``Int.natCast_mul, ``Int.natCast_ediv, ``Int.natCast_emod, ``Int.natCast_add,
      ``Nat.cast_ofNat, ``Int.natCast_one, ``Int.natCast_zero, ``Int.mul_comm, ``Int.mul_assoc,
      ``Int.mul_left_comm] do
    thms ← thms.addConst n
  -- with a proof step for `rfl` lemmas too: without it, `simp` reports no proof for them
  let ctx ← Simp.mkContext { implicitDefEqProofs := false } (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)
  let mut out := []
  for t in all do
    let isNat := (← whnfR (← inferType t)).isConstOf ``Nat
    let i := if isNat then
      mkApp3 (mkConst ``Nat.cast [0]) (mkConst ``Int) (mkConst ``instNatCastInt) t else t
    let (r, _) ← Meta.simp i ctx
    if let some pf := r.proof? then out := (← mkExpectedTypeHint pf (← mkEq i r.expr)) :: out
    -- `omega` moves the casts inside a quotient or a remainder and forgets that it is not negative
    if isNat then
      let le ← withLocalDeclD `z (mkConst ``Int) fun z => do
        mkLambdaFVars #[z] (← mkAppM ``LE.le #[mkIntLit 0, z])
      let nonneg := mkApp (mkConst ``Int.natCast_nonneg) t
      out := (← mkExpectedTypeHint (← mkEqMP (← mkCongrArg le (← r.getProof)) nonneg)
        (le.beta #[r.expr])) :: out
      match t.getAppFnArgs with
      | (``HDiv.hDiv, #[_, _, _, _, a, b]) => out := mkApp2 (mkConst ``Nat.div_le_self) a b :: out
      | (``HMod.hMod, #[_, _, _, _, a, b]) =>
        out := mkApp2 (mkConst ``Nat.mod_le) a b :: mkApp2 (mkConst ``mod_lt_or) a b :: out
      | _ => pure ()
  return out

/-- Closes `g` by `omega` with the local hypotheses, the bounds of the atoms and the normal forms of
    the nonlinear terms. Returns `false`,
    and leaves the state as it was, if `omega` fails. -/
def vcOmega (g : MVarId) : MetaM Bool := do
  let s ← saveState
  try
    let some g ← g.falseOrByContra | return true
    g.withContext do
      let hyps := (← getLCtx).foldl (init := #[]) fun hs d =>
        if d.isImplementationDetail then hs else hs.push d.toExpr
      let (atoms, nonlinear) ← collectTerms (← g.getType)
      Lean.Elab.Tactic.Omega.omega
        (hyps.toList ++ (← boundFacts atoms) ++ (← nonlinearFacts nonlinear)) g
    return true
  catch _ =>
    s.restore
    return false

/-- A proof of `p` by `vcOmega` in the current local context, or `none`. -/
def proveByOmega? (p : Expr) : MetaM (Option Expr) := do
  let m ← mkFreshExprMVar p
  if ← vcOmega m.mvarId! then return some (← instantiateMVars m) else return none

/-- `omega`, with the bounds of the words, addresses and slots in the goal and the hypotheses. -/
elab "vc_omega" : tactic => do
  let g ← getMainGoal
  unless ← vcOmega g do throwError "vc_omega failed"
  replaceMainGoal []

end Ratsol.VC
