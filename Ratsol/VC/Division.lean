import Lean
import Ratsol.Spec.Lemmas

/-!
# Quotients and remainders of a specification

`/` and `%` in a specification round toward zero, as Solidity's do (`Int.tdiv`, `Int.tmod`). `omega`
and the rest of `vc_meets` know Lean's `/` and `%` on `Int`, whose remainder is never negative. The
two agree when the dividend is not negative, and only the sign of the dividend matters. So the
simprocs `truncDiv` and `truncMod` write `a.tdiv b` and `a.tmod b`

- as `a / b` and `a % b`, when `a` is built from natural numbers without a subtraction, as every
  expression on unsigned values is;
- by the sign of `a` otherwise: `if 0 ≤ a then a / b else -(-a / b)`.

`omega` takes no remainder by a negative number, so `truncMod` first drops the sign of a literal
divisor, which does not change the remainder.

They run only when named in `simp only [...]`.
-/

namespace Ratsol.VC

open Lean Meta

theorem tdiv_eq_ite (a b : Int) : a.tdiv b = if 0 ≤ a then a / b else -(-a / b) := by
  split
  · exact Int.tdiv_eq_ediv_of_nonneg ‹_›
  · rw [← Int.tdiv_eq_ediv_of_nonneg (by omega), Int.neg_tdiv, Int.neg_neg]

theorem tmod_eq_ite (a b : Int) : a.tmod b = if 0 ≤ a then a % b else -(-a % b) := by
  split
  · exact Int.tmod_eq_emod_of_nonneg ‹_›
  · rw [← Int.tmod_eq_emod_of_nonneg (by omega), Int.neg_tmod, Int.neg_neg]

theorem tmod_of_eq_neg {b n : Int} (a : Int) (h : b = -n) : a.tmod b = a.tmod n := by
  rw [h, Int.tmod_neg]

theorem emod_nonneg_of_nonneg {a b : Int} (ha : 0 ≤ a) : 0 ≤ a % b := by
  by_cases hb : b = 0
  · subst hb; rwa [Int.emod_zero]
  · exact Int.emod_nonneg a hb

theorem cond_nonneg {c : Prop} {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ Ratsol.Spec.cond c a b := by
  classical rw [Ratsol.Spec.cond_eq_if]; split <;> assumption

/-- A proof of `0 ≤ e`, for an integer `e` built from casts of natural numbers and literals with `+`,
    `*`, `/`, `%`, powers and conditions. -/
partial def nonnegProof? (e : Expr) : MetaM (Option Expr) := do
  let bin (thm : Name) (a b : Expr) : MetaM (Option Expr) := do
    let some ha ← nonnegProof? a | return none
    let some hb ← nonnegProof? b | return none
    return some (← mkAppM thm #[ha, hb])
  match e.consumeMData.getAppFnArgs with
  | (``Nat.cast, #[_, _, n]) => return some (mkApp (mkConst ``Int.natCast_nonneg) n)
  | (``OfNat.ofNat, #[_, .lit _, _]) =>
    return some (← mkDecideProof (← mkAppM ``LE.le #[mkIntLit 0, e]))
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => bin ``Int.add_nonneg a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) => bin ``Int.mul_nonneg a b
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => bin ``Int.ediv_nonneg a b
  | (``HMod.hMod, #[_, _, _, _, a, b]) =>
    let some ha ← nonnegProof? a | return none
    return some (← mkAppOptM ``emod_nonneg_of_nonneg #[a, b, ha])
  | (``HPow.hPow, #[_, .const ``Nat _, _, _, a, k]) =>
    let some ha ← nonnegProof? a | return none
    return some (← mkExpectedTypeHint (← mkAppOptM ``Int.pow_nonneg #[a, k, ha])
      (← mkAppM ``LE.le #[mkIntLit 0, e]))
  | (``Ratsol.Spec.cond, #[c, a, b]) =>
    let some ha ← nonnegProof? a | return none
    let some hb ← nonnegProof? b | return none
    return some (← mkAppOptM ``cond_nonneg #[c, a, b, ha, hb])
  | _ => return none

/-- `a.tdiv b` as `a / b`, by the sign of `a` if it is not known. -/
simproc_decl truncDiv (Int.tdiv _ _) := fun e => do
  let_expr Int.tdiv a b := e | return .continue
  let pf ← match ← nonnegProof? a with
    | some h => mkAppOptM ``Int.tdiv_eq_ediv_of_nonneg #[a, b, h]
    | none => pure (mkApp2 (mkConst ``tdiv_eq_ite) a b)
  let_expr Eq _ _ rhs := ← instantiateMVars (← inferType pf) | return .continue
  return .done { expr := rhs, proof? := some pf }

/-- The value of an integer literal, with `-` in front or written as a difference, as `0 - 2`. -/
partial def intLit? (e : Expr) : MetaM (Option Int) := do
  if let some n ← getIntValue? e then return some n
  match e.consumeMData.getAppFnArgs with
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
    let some a ← intLit? a | return none
    let some b ← intLit? b | return none
    return some (a - b)
  | _ => return none

/-- `a.tmod b` as `a % b`, by the sign of `a` if it is not known. -/
simproc_decl truncMod (Int.tmod _ _) := fun e => do
  let_expr Int.tmod a b := e | return .continue
  if let some n ← intLit? b then
    if n < 0 then
      let n := mkIntLit (-n)
      let h ← mkDecideProof (← mkEq b (← mkAppM ``Neg.neg #[n]))
      return .visit
        { expr := mkApp2 (mkConst ``Int.tmod) a n, proof? := some (← mkAppM ``tmod_of_eq_neg #[a, h]) }
  let pf ← match ← nonnegProof? a with
    | some h => mkAppOptM ``Int.tmod_eq_emod_of_nonneg #[a, b, h]
    | none => pure (mkApp2 (mkConst ``tmod_eq_ite) a b)
  let_expr Eq _ _ rhs := ← instantiateMVars (← inferType pf) | return .continue
  return .done { expr := rhs, proof? := some pf }

end Ratsol.VC
