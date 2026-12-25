import Ratsol.VC.Omega

/-!
# Bitwise operations of packed storage as arithmetic

`solc` reads and writes packed fields with masks: `and(w, mask)` keeps some bits of a word,
`or(a, b)` puts fields together. Once words are numbers (`Ratsol.UInt256.land_ofNat`,
`lor_ofNat`), these are `x &&& c` and `a ||| b` on `Nat`, which `omega` cannot read. This file turns
them into `/`, `%`, `*` and `+`:

* `andMask`: `x &&& c` (or `c &&& x`) for a literal mask `c` that is one run of ones, from bit `o`
  to bit `o + w` (`x / 2 ^ o % 2 ^ w * 2 ^ o`, lemma `and_run`), or that is all ones below `2 ^ 256`
  except one run of zeros (the bits outside the run, lemma `and_hole`). A mask with more runs of
  whole bytes, such as the one that clears two fields with another between them, is split into its
  lowest run and the rest (lemma `and_split`).
* `orSep`: `a ||| b` as `a + b` when the bits of `a` are all at or above some bit `p` and `b < 2 ^ p`
  (lemma `or_sep`), and `(h + l) ||| b` as `h + (l ||| b)` when `h` is above `p` and both `l` and
  `b` are below (lemma `or_add_left`), with the operands in either order. A sum of several fields is
  cut into `h + l` at each of its `+` in turn (`cuts`), so `b` can lie between any two of them. The
  side conditions are proved by `vc_omega`, trying the powers of two that appear in the term and the
  lowest bit of each constant field (`lowBits`).

Both are simprocs that only run when named (`simp only [andMask, orSep, ...]`): `orSep` calls
`omega` and should not run in every `simp`.
-/

namespace Ratsol.VC

open Lean Meta

/-- The runs of ones of `c`, lowest first, as `(offset, width)` pairs. -/
partial def runs (c : Nat) (i : Nat := 0) (acc : Array (Nat × Nat) := #[]) : Array (Nat × Nat) :=
  if c = 0 then acc
  else if c % 2 = 0 then runs (c / 2) (i + 1) acc
  else
    let rec ones (c n : Nat) : Nat × Nat := if c % 2 = 1 then ones (c / 2) (n + 1) else (c, n)
    let (c', n) := ones c 0
    runs c' (i + n) (acc.push (i, n))

/-- A mask of one run of ones keeps the bits from `o` to `o + w`. -/
theorem and_run (x o w : Nat) : x &&& ((2 ^ w - 1) * 2 ^ o) = x / 2 ^ o % 2 ^ w * 2 ^ o := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
    ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  by_cases h : o ≤ i
  · simp [h, Nat.add_sub_cancel' h, Bool.and_comm]
  · simp [h]

/-- Numbers whose bits do not overlap: `or` is `+`. -/
theorem or_sep (a b p : Nat) (ha : a % 2 ^ p = 0) (hb : b < 2 ^ p) : a ||| b = a + b := by
  have ha' : a = 2 ^ p * (a / 2 ^ p) := by
    have := Nat.div_add_mod a (2 ^ p); rw [ha, Nat.add_zero] at this; exact this.symm
  rw [ha']
  generalize a / 2 ^ p = q
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add q hb, Nat.mul_comm, ← Nat.shiftLeft_eq,
    Nat.testBit_shiftLeft]
  by_cases h : j < p
  · simp [h]
  · have : b.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h, this, show j ≥ p by omega]

/-- A mask of `n` bits with a hole from bit `o` to bit `o + w` keeps the bits above and below it. -/
theorem and_hole (x o w n : Nat) :
    x &&& ((2 ^ (n - (o + w)) - 1) * 2 ^ (o + w) + (2 ^ o - 1))
      = x / 2 ^ (o + w) % 2 ^ (n - (o + w)) * 2 ^ (o + w) + x % 2 ^ o := by
  have hp : 2 ^ o ≤ 2 ^ (o + w) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have h1 : 2 ^ o - 1 < 2 ^ (o + w) := by have := Nat.two_pow_pos o; omega
  have h2 : x % 2 ^ o < 2 ^ (o + w) := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hp
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, Nat.mul_comm _ (2 ^ (o + w)), Nat.testBit_two_pow_mul_add _ h1,
    Nat.mul_comm _ (2 ^ (o + w)), Nat.testBit_two_pow_mul_add _ h2]
  by_cases hj : j < o + w
  · by_cases hjo : j < o
    · simp [hj, hjo, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
    · simp [hj, hjo, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  · simp only [hj, ite_false, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
      Nat.testBit_div_two_pow, Nat.sub_add_cancel (Nat.le_of_not_lt hj)]
    cases x.testBit j <;> simp

/-- A mask of two parts, one above bit `p` and one below it, keeps the bits of each. -/
theorem and_split (x hi lo p : Nat) (hhi : hi % 2 ^ p = 0) (hlo : lo < 2 ^ p) :
    x &&& (hi + lo) = (x &&& hi) + (x &&& lo) := by
  rw [← or_sep hi lo p hhi hlo, Nat.and_or_distrib_left]
  refine or_sep _ _ p ?_ (Nat.and_lt_two_pow x hlo)
  rw [Nat.and_mod_two_pow, hhi, Nat.and_zero]

/-- `or` into the low part of a sum whose high part is above bit `p`. -/
theorem or_add_left (h l b p : Nat) (hh : h % 2 ^ p = 0) (hl : l < 2 ^ p) (hb : b < 2 ^ p) :
    (h + l) ||| b = h + (l ||| b) := by
  have hlb : l ||| b < 2 ^ p := Nat.or_lt_two_pow hl hb
  rw [← or_sep h (l ||| b) p hh hlb, ← or_sep h l p hh hl, Nat.or_assoc]

/-- `x &&& c` (or `c &&& x`) for a literal `c`: one run of ones, all ones below `2 ^ 256` except one
    run of zeros, or several runs of whole bytes, split until each part is one of these. -/
simproc_decl andMask ((_ : Nat) &&& _) := fun e => do
  let_expr HAnd.hAnd _ _ _ _ a b := e | return .continue
  -- the mask on either side: `x &&& c`, or `c &&& x` through `Nat.and_comm`
  let (x, cv, comm) ← match ← getNatValue? (← instantiateMVars b) with
    | some cv => pure (a, cv, false)
    | none => match ← getNatValue? (← instantiateMVars a) with
      | some cv => pure (b, cv, true)
      | none => return .continue
  let comm? (pf : Expr) : MetaM Expr :=
    if comm then do mkEqTrans (← mkAppM ``Nat.and_comm #[a, b]) pf else pure pf
  let rs := runs cv
  if rs.size = 1 then
    let (o, w) := rs[0]!
    let rhs ← mkAppM ``HMul.hMul #[← mkAppM ``HMod.hMod #[← mkAppM ``HDiv.hDiv #[x, mkNatLit (2 ^ o)],
      mkNatLit (2 ^ w)], mkNatLit (2 ^ o)]
    let pf := mkApp3 (mkConst ``and_run) x (mkNatLit o) (mkNatLit w)
    return .visit { expr := rhs, proof? := some (← comm? pf) }
  else if rs.size = 2 && rs[0]!.1 = 0 && rs[1]!.1 + rs[1]!.2 = 256 then
    -- ones below bit `o`, zeros from `o` to `ow`, ones from `ow` to 256
    let o := rs[0]!.2
    let ow := rs[1]!.1
    let rhs ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[← mkAppM ``HMod.hMod #[← mkAppM ``HDiv.hDiv
      #[x, mkNatLit (2 ^ ow)], mkNatLit (2 ^ (256 - ow))], mkNatLit (2 ^ ow)],
      ← mkAppM ``HMod.hMod #[x, mkNatLit (2 ^ o)]]
    let pf := mkApp4 (mkConst ``and_hole) x (mkNatLit o) (mkNatLit (ow - o)) (mkNatLit 256)
    return .visit { expr := rhs, proof? := some (← comm? pf) }
  else if rs.size > 1 && rs.all (fun (o, w) => o % 8 = 0 && w % 8 = 0) then
    let p := rs[0]!.1 + rs[0]!.2
    let lo := cv % 2 ^ p
    let hi := cv - lo
    let part (c : Nat) : MetaM Expr := mkAppM ``HAnd.hAnd #[x, mkNatLit c]
    let hhi ← mkDecideProof
      (← mkEq (← mkAppM ``HMod.hMod #[mkNatLit hi, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit p]])
        (mkNatLit 0))
    let hlo ← mkDecideProof
      (← mkAppM ``LT.lt #[mkNatLit lo, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit p]])
    let pf := mkApp6 (mkConst ``and_split) x (mkNatLit hi) (mkNatLit lo) (mkNatLit p) hhi hlo
    return .visit { expr := ← mkAppM ``HAdd.hAdd #[← part hi, ← part lo],
                    proof? := some (← comm? pf) }
  else return .continue

/-- The exponents of the literal powers of two (above 1) in `e`. -/
partial def powLits (e : Expr) (acc : Array Nat := #[]) : MetaM (Array Nat) := do
  if let some n ← getNatValue? e then
    if n > 1 && 2 ^ n.log2 = n && !acc.contains n.log2 then return acc.push n.log2
    return acc
  match e with
  | .app f a => do let acc ← powLits f acc; powLits a acc
  | _ => return acc

/-- The terms of the sum `e`, in order. -/
partial def summands (e : Expr) : Array Expr :=
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => summands a ++ summands b
  | _ => #[e]

/-- The lowest bit of each literal in the sum `e`: a field with a constant value, such as
    `10 * 2 ^ 160`, is one literal, in which the power of two is not to be seen. -/
def lowBits (e : Expr) : MetaM (Array Nat) :=
  (summands e).filterMapM fun t => do
    let some n ← getNatValue? t | return none
    let some (o, _) := (runs n)[0]? | return none
    return if o > 0 then some o else none

/-- The ways to write the sum `x` as `h + l` without changing the order of its terms, as `h`, `l` and
    a proof of `x = h + l`; the outermost `+` comes first. -/
partial def cuts (x : Expr) : MetaM (Array (Expr × Expr × Expr)) := do
  let_expr HAdd.hAdd _ _ _ _ a b := x | return #[]
  let mut out := #[(a, b, ← mkEqRefl x)]
  for (h, m, pf) in ← cuts a do
    -- `x = (h + m) + b = h + (m + b)`
    let pf ← mkEqTrans (← mkCongrArg (← withLocalDeclD `a (mkConst ``Nat) fun a => do
      mkLambdaFVars #[a] (← mkAppM ``HAdd.hAdd #[a, b])) pf) (mkApp3 (mkConst ``Nat.add_assoc) h m b)
    out := out.push (h, ← mkAppM ``HAdd.hAdd #[m, b], pf)
  for (m, l, pf) in ← cuts b do
    -- `x = a + (m + l) = (a + m) + l`
    let pf ← mkEqTrans (← mkCongrArg (← withLocalDeclD `b (mkConst ``Nat) fun b => do
      mkLambdaFVars #[b] (← mkAppM ``HAdd.hAdd #[a, b])) pf)
      (← mkEqSymm (mkApp3 (mkConst ``Nat.add_assoc) a m l))
    out := out.push (← mkAppM ``HAdd.hAdd #[a, m], l, pf)
  return out

/-- `a ||| b` as `a + b` when their bits are apart, or `(h + l) ||| b` as `h + (l ||| b)`. -/
simproc_decl orSep ((_ : Nat) ||| _) := fun e => do
  let_expr HOr.hOr _ _ _ _ a b := e | return .continue
  let ps := (← powLits a) ++ (← powLits b) ++ (← lowBits a) ++ (← lowBits b)
  let ps := ps.toList.eraseDups.toArray.qsort (· < ·)
  let pow2 (p : Nat) : Expr := mkNatLit (2 ^ p)
  -- `x ||| y` with `x` above bit `p` and `y` below it, in either order
  for p in ps do
    for (x, y, swap) in [(a, b, false), (b, a, true)] do
      let some hx ← proveByOmega? (← mkEq (← mkAppM ``HMod.hMod #[x, pow2 p]) (mkNatLit 0)) | continue
      let some hy ← proveByOmega? (← mkAppM ``LT.lt #[y, pow2 p]) | continue
      let pf := mkApp5 (mkConst ``or_sep) x y (mkNatLit p) hx hy
      let pf ← if swap then mkEqTrans (← mkAppM ``Nat.or_comm #[a, b]) pf else pure pf
      return .visit { expr := ← mkAppM ``HAdd.hAdd #[x, y], proof? := some pf }
  -- `(h + l) ||| y` with `h` above bit `p` and `l`, `y` below it, in either order
  for (x, y, swap) in [(a, b, false), (b, a, true)] do
    for (h, l, hx) in ← cuts x do
      for p in ps do
        let some hh ← proveByOmega? (← mkEq (← mkAppM ``HMod.hMod #[h, pow2 p]) (mkNatLit 0))
          | continue
        let some hl ← proveByOmega? (← mkAppM ``LT.lt #[l, pow2 p]) | continue
        let some hy ← proveByOmega? (← mkAppM ``LT.lt #[y, pow2 p]) | continue
        let rhs ← mkAppM ``HAdd.hAdd #[h, ← mkAppM ``HOr.hOr #[l, y]]
        let or ← withLocalDeclD `x (mkConst ``Nat) fun x => do
          mkLambdaFVars #[x] (← mkAppM ``HOr.hOr #[x, y])
        let pf ← mkEqTrans (← mkCongrArg or hx)
          (mkApp7 (mkConst ``or_add_left) h l y (mkNatLit p) hh hl hy)
        let pf ← if swap then mkEqTrans (← mkAppM ``Nat.or_comm #[a, b]) pf else pure pf
        return .visit { expr := rhs, proof? := some pf }
  return .continue

end Ratsol.VC
