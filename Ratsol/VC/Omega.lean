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

/-- The atoms of `e` that have a bound, outside binders. Shared subterms are visited once. -/
def collectAtoms (e : Expr) (acc : IO.Ref (Std.HashSet Expr)) : MetaM Unit :=
  e.forEach' fun s => do
    if !s.hasLooseBVars && (s.isAppOfArity ``Ratsol.Spec.slotWord 2 || s.isAppOfArity ``Fin.val 2
        || s.isAppOfArity ``EvmYul.UInt256.toNat 1) then
      acc.modify (·.insert s)
    return true

/-- The bounds of the atoms of the goal `ty` and of the propositions in the local context. -/
def boundFacts (ty : Expr) : MetaM (List Expr) := do
  let acc ← IO.mkRef {}
  collectAtoms (← instantiateMVars ty) acc
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if ← isProp d.type then collectAtoms (← instantiateMVars d.type) acc
  let mut out := []
  for a in (← acc.get).toList do
    if let some p ← boundProof? a then out := p :: out
  return out

/-- Closes `g` by `omega` with the local hypotheses and the bounds of the atoms. Returns `false`,
    and leaves the state as it was, if `omega` fails. -/
def vcOmega (g : MVarId) : MetaM Bool := do
  let s ← saveState
  try
    let some g ← g.falseOrByContra | return true
    g.withContext do
      let hyps := (← getLCtx).foldl (init := #[]) fun hs d =>
        if d.isImplementationDetail then hs else hs.push d.toExpr
      Lean.Elab.Tactic.Omega.omega (hyps.toList ++ (← boundFacts (← g.getType))) g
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
