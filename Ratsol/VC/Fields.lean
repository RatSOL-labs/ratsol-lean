import Ratsol.VC.Bitwise

/-!
# Reading a field of a word written field by field

After `orSep` (`Ratsol.VC.Bitwise`), a word that code puts together from several fields is a sum, such
as `h * 2 ^ 64 + l`, and a field is read from it by `/ 2 ^ p` and `% 2 ^ n`. `omega` reads these terms,
but does not always find a proof, since it is not complete: for
`w = 2 ^ 128 + (l + 100) * 2 ^ 64 + l` it gives up on `w % 2 ^ 64 < w / 2 ^ 64 % 2 ^ 64`. This file does
the reading itself:

* `readDiv`: `s / 2 ^ p` without the division for the terms of the sum `s` that are multiples of
  `2 ^ p` (lemma `read_div`). `solc`'s masks also give `x * 2 ^ p / 2 ^ p`, which is `x`.
* `readMod`: `s % 2 ^ p` without the terms that are multiples of `2 ^ p` (lemma `read_mod`).
* `castDiv`, `castMod`: a specification reads a field on integers, `↑s / 2 ^ p`; these move the cast
  outside, so that the two above apply.

All are simprocs that only run when named.
-/

namespace Ratsol.VC

open Lean Meta

/-- A quotient of a sum whose part `c * h` is a multiple of the divisor. -/
theorem read_div {s c h l : Nat} (hs : s = c * h + l) (hc : 0 < c) : s / c = h + l / c := by
  rw [hs, Nat.mul_add_div hc]

/-- `read_div` when nothing else is in the sum. -/
theorem read_div_mul {s c h : Nat} (hs : s = c * h + 0) (hc : 0 < c) : s / c = h := by
  rw [hs, Nat.add_zero, Nat.mul_div_cancel_left h hc]

/-- A remainder of a sum whose part `c * h` is a multiple of the divisor. -/
theorem read_mod {s c h l : Nat} (hs : s = c * h + l) : s % c = l % c := by
  rw [hs, Nat.mul_add_mod]

/-- `read_mod` when nothing else is in the sum. -/
theorem read_mod_mul {s c h : Nat} (hs : s = c * h + 0) : s % c = 0 := by
  rw [hs, Nat.add_zero, Nat.mul_mod_right]

/-- The sum of `es`, or 0. -/
def mkSum (es : Array Expr) : MetaM Expr :=
  if es.isEmpty then return mkNatLit 0
  else es[1:].foldlM (init := es[0]!) fun s e => mkAppM ``HAdd.hAdd #[s, e]

/-- `t / c`, and the variable part of `t`, if `t` is a literal, or a product with a literal, that is a
    multiple of `c`. -/
def divideTerm? (c : Nat) (t : Expr) : MetaM (Option (Expr × Option Expr)) := do
  if let some n ← getNatValue? t then
    return if n % c = 0 then some (mkNatLit (n / c), none) else none
  let_expr HMul.hMul _ _ _ _ a b := t | return none
  for (x, m) in [(a, b), (b, a)] do
    let some n ← getNatValue? m | continue
    if n % c = 0 then
      let q ← if n = c then pure x else mkAppM ``HMul.hMul #[x, mkNatLit (n / c)]
      return some (q, some x)
  return none

/-- For a sum `s` with terms that are multiples of `c`, the sum `h` of these terms divided by `c`, the
    sum `l` of the others (`none` if there are none), and a proof of `s = c * h + l`. -/
def splitMultiples? (s : Expr) (c : Nat) : MetaM (Option (Expr × Option Expr × Expr)) := do
  let mut high := #[]
  let mut low := #[]
  let mut vars := #[]
  for t in summands s do
    match ← divideTerm? c t with
    | some (q, x?) =>
      high := high.push q
      vars := vars ++ x?.toArray
    | none =>
      low := low.push t
      vars := vars.push t
  if high.isEmpty then return none
  let h ← mkSum high
  let l ← mkSum low
  let eq ← mkEq s (← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[mkNatLit c, h], l])
  -- `omega` gets variables for the fields, so it does not look inside them
  let decls := vars.mapIdx fun i _ => (Name.mkSimple s!"x{i}", mkConst ``Nat)
  let pf? ← withLocalDeclsDND decls fun xs => do
    let some pf ← omegaProof? (eq.replace fun t => (vars.idxOf? t).map (xs[·]!)) [] | return none
    return some (← mkLambdaFVars xs pf)
  let some pf := pf? | return none
  return some (h, if low.isEmpty then none else some l, mkAppN pf vars)

/-- The literal power of two `m`, if it is above 1. -/
def powerOfTwo? (m : Expr) : MetaM (Option Nat) := do
  let some c ← getNatValue? (← instantiateMVars m) | return none
  return if c > 1 && 2 ^ c.log2 = c then some c else none

/-- `s / 2 ^ p` without the division for the terms of `s` that are multiples of `2 ^ p`. -/
simproc_decl readDiv ((_ : Nat) / _) := fun e => do
  let_expr HDiv.hDiv _ _ _ _ s m := e | return .continue
  let some c ← powerOfTwo? m | return .continue
  let some (h, l?, hs) ← splitMultiples? s c | return .continue
  let hc ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit c])
  match l? with
  | none => return .visit { expr := h, proof? := some (← mkAppM ``read_div_mul #[hs, hc]) }
  | some l =>
    let rhs ← mkAppM ``HAdd.hAdd #[h, ← mkAppM ``HDiv.hDiv #[l, mkNatLit c]]
    return .visit { expr := rhs, proof? := some (← mkAppM ``read_div #[hs, hc]) }

/-- `s % 2 ^ p` without the terms of `s` that are multiples of `2 ^ p`. -/
simproc_decl readMod ((_ : Nat) % _) := fun e => do
  let_expr HMod.hMod _ _ _ _ s m := e | return .continue
  let some c ← powerOfTwo? m | return .continue
  let some (_, l?, hs) ← splitMultiples? s c | return .continue
  match l? with
  | none => return .visit { expr := mkNatLit 0, proof? := some (← mkAppM ``read_mod_mul #[hs]) }
  | some l =>
    let rhs ← mkAppM ``HMod.hMod #[l, mkNatLit c]
    return .visit { expr := rhs, proof? := some (← mkAppM ``read_mod #[hs]) }

/-- A quotient of casts, with the divisor `m` as a literal. -/
theorem natCast_div_eq {a c : Nat} {m : Int} (hm : (c : Int) = m) :
    (a : Int) / m = ((a / c : Nat) : Int) := by
  rw [← hm, Int.natCast_ediv]

/-- A remainder of casts, with the divisor `m` as a literal. -/
theorem natCast_mod_eq {a c : Nat} {m : Int} (hm : (c : Int) = m) :
    (a : Int) % m = ((a % c : Nat) : Int) := by
  rw [← hm, Int.natCast_emod]

/-- For a literal power of two `m` on integers, a proof of `↑c = m` for `c` on natural numbers. -/
def castPowerOfTwo? (m : Expr) : MetaM (Option Expr) := do
  let some c ← getIntValue? (← instantiateMVars m) | return none
  let c := c.toNat
  unless c > 1 && 2 ^ c.log2 = c do return none
  let cast := mkApp3 (mkConst ``Nat.cast [0]) (mkConst ``Int) (mkConst ``instNatCastInt) (mkNatLit c)
  return some (← mkExpectedTypeHint (← mkEqRefl m) (← mkEq cast m))

/-- `↑a / 2 ^ p` on integers, as a specification reads a field, as the cast of `a / 2 ^ p`. -/
simproc_decl castDiv ((_ : Int) / _) := fun e => do
  let_expr HDiv.hDiv _ _ _ _ a m := e | return .continue
  let_expr Nat.cast _ _ n := a | return .continue
  let some hm ← castPowerOfTwo? m | return .continue
  let pf ← mkAppOptM ``natCast_div_eq #[n, none, none, hm]
  let some (_, _, rhs) := (← inferType pf).eq? | return .continue
  return .visit { expr := rhs, proof? := some pf }

/-- `↑a % 2 ^ p` on integers, as a specification reads a field, as the cast of `a % 2 ^ p`. -/
simproc_decl castMod ((_ : Int) % _) := fun e => do
  let_expr HMod.hMod _ _ _ _ a m := e | return .continue
  let_expr Nat.cast _ _ n := a | return .continue
  let some hm ← castPowerOfTwo? m | return .continue
  let pf ← mkAppOptM ``natCast_mod_eq #[n, none, none, hm]
  let some (_, _, rhs) := (← inferType pf).eq? | return .continue
  return .visit { expr := rhs, proof? := some pf }

end Ratsol.VC
