import Lean.Elab.Tactic.Omega
import Ratsol.Math.Signed
import Ratsol.Spec.Lemmas

/-!
# `vc_omega`: `omega` that knows the bounds of words, addresses and slots

After symbolic execution, a goal about a call is arithmetic over atoms that `omega` cannot see
inside: a word's value (`x.toNat`, `x.val.val`), an address (`a.val`) and a storage slot as the
specification reads it (`slotWord σ k`). Each has a bound that the goal does not state, and without
it `omega` fails on facts such as `x.toNat % 2 ^ 256 = x.toNat`.

`vc_omega` collects these atoms from the goal and from the hypotheses, adds the bound of each
(`< 2 ^ 256`, `< 2 ^ 160` for an address, `< n` for any `Fin n` with a numeral `n`), and calls
`omega`. The signed value of a number (`signedValue N x`) and its sign extension (`signExtend N x`)
are atoms too: what is added for them is their value in each case of the sign. `proveByOmega?` does
the same for a proposition and returns the proof, for simprocs that need a side condition
(`Ratsol.VC.orSep`).

`omega` takes a product of two variables, and a quotient or a remainder by a variable, as an atom,
and compares atoms as they are written. The code's `x * y / d` is on natural numbers and the
specification's on integers, so for each such term `vc_omega` also adds the equation with its normal
form (`nonlinearFacts`): the casts at the variables, products of sums multiplied out, and the factors
of a product in one order.
It also adds the bounds of a quotient and of a remainder, and nothing else about them.

For a root `Nat.sqrt a`, the result of `sqrt`, it adds what defines it (`sqrt_facts`): `a` is between
its square and the square of the next number. For a logarithm `Nat.log2 a`, the result of `log2`, it
adds the same with powers of two (`log2_facts`).

A power with a variable exponent is an atom for `omega` too, one on natural numbers and another on
integers. For each, `vc_omega` adds that the two are equal, with the exponent as the code has it
(`powerFacts`), that a power of a positive number is positive, which powers of two fit in a word,
and how `b ^ (k - n)` relates to `b ^ k`.

When a fact is about a multiple, such as an invariant `b == a * 2` over two fields of one slot, `omega`
is first given each word that a field is read from as the sum of its parts (`omegaWithFields`): without
them, it can run without end.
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

/-- A signed value, by the sign: `h` is `2 ^ (bits - 1)` and `p` is `2 ^ bits`, as numerals. -/
theorem signedValue_cases {bits h p : Nat} (x : Nat) (hh : 2 ^ (bits - 1) = h) (hp : 2 ^ bits = p) :
    (x < h ∧ Ratsol.Math.signedValue bits x = x) ∨
      (h ≤ x ∧ Ratsol.Math.signedValue bits x = (x : Int) - p) := by
  subst hh hp
  unfold Ratsol.Math.signedValue
  split
  · exact .inl ⟨‹_›, rfl⟩
  · exact .inr ⟨Nat.le_of_not_lt ‹_›, by push_cast; rfl⟩

/-- A sign extension, by the sign: `h` is `2 ^ (bits - 1)` and `d` is `2 ^ 256 - 2 ^ bits`, as
    numerals. -/
theorem signExtend_cases {bits h d : Nat} (x : Nat) (hh : 2 ^ (bits - 1) = h)
    (hd : 2 ^ 256 - 2 ^ bits = d) :
    (x < h ∧ Ratsol.Abi.signExtend bits x = x) ∨
      (h ≤ x ∧ Ratsol.Abi.signExtend bits x = x + d) := by
  subst hh hd
  unfold Ratsol.Abi.signExtend
  split
  · exact .inl ⟨‹_›, rfl⟩
  · exact .inr ⟨Nat.le_of_not_lt ‹_›, rfl⟩

/-- `signedValue_cases` or `signExtend_cases` for the atom `a`, if its width is a numeral. -/
def signProof? (a : Expr) : MetaM (Option Expr) := do
  let some bits ← evalNat (a.getArg! 0) | return none
  if bits > 256 then return none
  let half := mkNatLit (2 ^ (bits - 1))
  let refl (n : Nat) : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit n)
  let (thm, n) := if a.isAppOf ``Ratsol.Math.signedValue then (``signedValue_cases, 2 ^ bits)
    else (``signExtend_cases, 2 ^ 256 - 2 ^ bits)
  return some (mkAppN (mkConst thm) #[a.getArg! 0, half, mkNatLit n, a.getArg! 1,
    refl (2 ^ (bits - 1)), refl n])

/-- Is `e` a signed value or a sign extension? -/
def isSignAtom (e : Expr) : Bool :=
  e.isAppOfArity ``Ratsol.Math.signedValue 2 || e.isAppOfArity ``Ratsol.Abi.signExtend 2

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

/-- Is `e` a root `Nat.sqrt a`? -/
def isSqrt (e : Expr) : Bool := e.isAppOfArity ``Nat.sqrt 1

/-- `Nat.sqrt a` is the largest number whose square is at most `a`. The second bound is also written
without a product of sums, and the last says that the root of a word is far from the size of one. -/
theorem sqrt_facts (a : Nat) : a.sqrt * a.sqrt ≤ a ∧ a < (a.sqrt + 1) * (a.sqrt + 1) ∧
    a ≤ a.sqrt * a.sqrt + 2 * a.sqrt ∧ a.sqrt ≤ a ∧ (a.sqrt < 2 ^ 128 ∨ 2 ^ 256 ≤ a) := by
  have h1 := Nat.sqrt_le a
  have h2 := Nat.lt_succ_sqrt a
  have h3 : (a.sqrt + 1) * (a.sqrt + 1) = a.sqrt * a.sqrt + 2 * a.sqrt + 1 := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  refine ⟨h1, h2, by simp only [Nat.succ_eq_add_one] at h2; omega, ?_, ?_⟩
  · exact Nat.le_trans (Nat.le_mul_self _) h1
  · rcases Nat.lt_or_ge a.sqrt (2 ^ 128) with h | h
    · exact .inl h
    · have h4 := Nat.mul_le_mul h h
      exact .inr (by omega)

/-- Is `e` a logarithm `Nat.log2 a`? -/
def isLog2 (e : Expr) : Bool := e.isAppOfArity ``Nat.log2 1

/-- `Nat.log2 a` is the largest exponent whose power of two is at most `a`, or 0 for `a = 0`. The last
bound says that the logarithm of a word is below 256. -/
theorem log2_facts (a : Nat) : (a = 0 ∧ a.log2 = 0 ∨ 2 ^ a.log2 ≤ a) ∧ a < 2 ^ (a.log2 + 1) ∧
    (a.log2 < 256 ∨ 2 ^ 256 ≤ a) := by
  refine ⟨?_, Nat.lt_log2_self, ?_⟩
  · rcases Nat.eq_zero_or_pos a with rfl | h
    · exact .inl ⟨rfl, Nat.log2_zero⟩
    · exact .inr (Nat.log2_self_le (by omega))
  · rcases Nat.lt_or_ge a (2 ^ 256) with h | h
    · rcases Nat.eq_zero_or_pos a with rfl | h0
      · exact .inl (by rw [Nat.log2_zero]; decide)
      · exact .inl ((Nat.log2_lt (by omega)).2 h)
    · exact .inr h

/-- Is `e` a power that `omega` may not read: one with a variable, or any on `Int`, such as a
    specification's `10 ** 18`, whose exponent is an integer made a natural number? -/
def isPower (e : Expr) : Bool :=
  match e.getAppFnArgs with
  | (``HPow.hPow, #[.const t _, .const ``Nat _, _, _, _, _]) =>
    t == ``Int || (t == ``Nat && e.hasFVar)
  | _ => false

theorem pow_eq_cast {b : Int} {b' : Nat} (k : Nat) (hb : b = b') : b ^ k = ((b' ^ k : Nat) : Int) := by
  rw [hb, Int.natCast_pow]

theorem pow_toNat_eq_cast {b i : Int} {b' k : Nat} (hb : b = b') (hi : i = k) :
    b ^ i.toNat = ((b' ^ k : Nat) : Int) := by
  rw [hb, hi, Int.toNat_natCast, Int.natCast_pow]

/-- A power with a smaller exponent, such as `2 ^ (r - 1)`. -/
theorem pow_sub_or (b k n : Nat) : k < n ∨ b ^ k = b ^ n * b ^ (k - n) := by
  rcases Nat.lt_or_ge k n with h | h
  · exact .inl h
  · exact .inr (by rw [← Nat.pow_add, Nat.add_sub_cancel' h])

/-- Which powers of two fit in a word. -/
theorem two_pow_word (k : Nat) : k < 256 ∧ 2 ^ k < 2 ^ 256 ∨ 256 ≤ k ∧ 2 ^ 256 ≤ 2 ^ k := by
  rcases Nat.lt_or_ge k 256 with h | h
  · exact .inl ⟨h, Nat.pow_lt_pow_right (by decide) h⟩
  · exact .inr ⟨h, Nat.pow_le_pow_right (by decide) h⟩

theorem pow_pos_or (b k : Nat) : b = 0 ∨ 0 < b ^ k :=
  (Nat.eq_zero_or_pos b).imp_right (Nat.pow_pos ·)

/-- The terms `vc_omega` adds facts about. -/
structure Terms where
  /-- The atoms that have a bound (`isBoundedAtom`). -/
  atoms : Std.HashSet Expr := {}
  /-- The signed values and sign extensions (`isSignAtom`). -/
  signs : Std.HashSet Expr := {}
  /-- The products, quotients and remainders of variables (`isNonlinear`). -/
  nonlinear : Std.HashSet Expr := {}
  /-- The roots `Nat.sqrt a`. -/
  roots : Std.HashSet Expr := {}
  /-- The logarithms `Nat.log2 a`. -/
  logs : Std.HashSet Expr := {}
  /-- The powers with a variable (`isPower`). -/
  powers : Std.HashSet Expr := {}

/-- Adds the terms of `e`, outside binders. All kinds in one pass, in which shared subterms are
    visited once: `vc_omega` runs very often. -/
def Terms.collect (e : Expr) (acc : IO.Ref Terms) : MetaM Unit := do
  (← instantiateMVars e).forEach' fun s => do
    unless s.hasLooseBVars do
      if isBoundedAtom s then acc.modify fun t => { t with atoms := t.atoms.insert s }
      else if isSignAtom s then acc.modify fun t => { t with signs := t.signs.insert s }
      else if isNonlinear s then acc.modify fun t => { t with nonlinear := t.nonlinear.insert s }
      else if isSqrt s then acc.modify fun t => { t with roots := t.roots.insert s }
      else if isLog2 s then acc.modify fun t => { t with logs := t.logs.insert s }
      else if isPower s then acc.modify fun t => { t with powers := t.powers.insert s }
    return true

/-- The terms of the goal `ty` and of the propositions in the local context. -/
def collectTerms (ty : Expr) (acc : IO.Ref Terms) : MetaM Unit := do
  Terms.collect ty acc
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if ← isProp d.type then Terms.collect d.type acc

/-- `sqrt_facts` for each root and `log2_facts` for each logarithm. Their products and powers are added
    to the terms in `acc`. -/
def definingFacts (acc : IO.Ref Terms) : MetaM (List Expr) := do
  let terms ← acc.get
  let facts := terms.roots.toList.map (``sqrt_facts, ·) ++ terms.logs.toList.map (``log2_facts, ·)
  facts.mapM fun (thm, r) => do
    let pf := mkApp (mkConst thm) r.appArg!
    Terms.collect (← inferType pf) acc
    return pf

/-- The bounds of `atoms`. -/
def boundFacts (atoms : Std.HashSet Expr) : MetaM (List Expr) :=
  atoms.toList.filterMapM fun a => boundProof? a

/-- The natural number that the integer `e` is the cast of, when `e` is built from casts and numerals
    with `+`, `*`, `/`, `%` and `^`: `x * (s + 1)` for `↑x * (↑s + 1)`. -/
partial def uncast? (e : Expr) : MetaM (Option Expr) := do
  let bin (op : Name) (a b : Expr) : MetaM (Option Expr) := do
    let some a ← uncast? a | return none
    let some b ← uncast? b | return none
    return some (← mkAppM op #[a, b])
  -- `simp` leaves a mark on the numerals that a cast lemma writes
  match e.consumeMData.getAppFnArgs with
  | (``Nat.cast, #[_, _, n]) => return some n
  | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => return some (mkNatLit n)
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => bin ``HAdd.hAdd a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) => bin ``HMul.hMul a b
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => bin ``HDiv.hDiv a b
  | (``HMod.hMod, #[_, _, _, _, a, b]) => bin ``HMod.hMod a b
  | (``HPow.hPow, #[_, .const ``Nat _, _, _, a, k]) =>
    let some a ← uncast? a | return none
    let k ← match k.getAppFnArgs with
      | (``Int.toNat, #[i]) => pure ((← uncast? i).getD k)
      | _ => pure k
    return some (← mkAppM ``HPow.hPow #[a, k])
  | _ => return none

theorem mod_lt_or (a b : Nat) : b = 0 ∨ a % b < b :=
  (Nat.eq_zero_or_pos b).imp_right (Nat.mod_lt a)

/-- The `simp` context that moves the casts of natural numbers to the variables, with `extra`. -/
def castContext (extra : List Name := []) : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for n in [``Int.natCast_mul, ``Int.natCast_ediv, ``Int.natCast_emod, ``Int.natCast_add,
      ``Int.natCast_pow, ``Nat.cast_ofNat, ``Int.natCast_one, ``Int.natCast_zero,
      ``Int.toNat_natCast, ``Int.toNat_natCast_add_one] ++ extra do
    thms ← thms.addConst n
  -- with a proof step for `rfl` lemmas too: without it, `simp` reports no proof for them
  Simp.mkContext { implicitDefEqProofs := false } (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)

/-- A proof that the integer `e` is the cast of `n`, its `uncast?`. -/
def castProof? (e n : Expr) (ctx : Simp.Context) : MetaM (Option Expr) := do
  let cast := mkApp3 (mkConst ``Nat.cast [0]) (mkConst ``Int) (mkConst ``instNatCastInt) n
  let (r, _) ← Meta.simp e ctx
  let (r', _) ← Meta.simp cast ctx
  -- a numeral has another instance when it comes from a cast
  unless ← withReducibleAndInstances (isDefEq r.expr r'.expr) do return none
  return some (← mkExpectedTypeHint (← mkEqTrans (← r.getProof) (← mkEqSymm (← r'.getProof)))
    (← mkEq e cast))

/-- What `powerFacts` adds about the power `b ^ k` on `Nat`: that it is positive when `b` is; for
    `b = 2`, whether it fits in a word; and for an exponent `k' - n` with a numeral `n` of at most 256,
    how it relates to `b ^ k'`. -/
def natPowerFacts (b k : Expr) : MetaM (List Expr) := do
  let mut out := [mkApp2 (mkConst ``pow_pos_or) b k]
  if (← evalNat b) == some 2 && k.hasFVar then out := mkApp (mkConst ``two_pow_word) k :: out
  if let (``HSub.hSub, #[_, _, _, _, k', n]) := k.getAppFnArgs then
    if let some v ← evalNat n then
      if v ≤ 256 then out := mkApp3 (mkConst ``pow_sub_or) b k' n :: out
  return out

/-- For each of the `powers`: on `Int`, that it is the cast of the power on `Nat` (`uncast?`); and what
    `natPowerFacts` says of the power on `Nat`. -/
def powerFacts (powers : Std.HashSet Expr) : MetaM (List Expr) := do
  if powers.isEmpty then return []
  let ctx ← castContext
  let mut out := []
  for t in powers do
    let (``HPow.hPow, #[ty, _, _, _, b, k]) := t.getAppFnArgs | continue
    if ty.isConstOf ``Nat then
      out := (← natPowerFacts b k) ++ out
      continue
    let some b' ← uncast? b | continue
    let some hb ← castProof? b b' ctx | continue
    let mut k' := k
    let mut pf ← mkAppM ``pow_eq_cast #[k, hb]
    if let (``Int.toNat, #[i]) := k.getAppFnArgs then
      if let some n ← uncast? i then
        if let some hi ← castProof? i n ctx then
          k' := n
          pf ← mkAppM ``pow_toNat_eq_cast #[hb, hi]
    out := pf :: (← natPowerFacts b' k') ++ out
  return out

/-- For each of the `nonlinear` terms, as an integer, the equation with its normal form: the casts at
    the variables, products of sums multiplied out, and the factors of a product in one order. Two
    terms with the same normal form are then equal for `omega`. For a term
    on `Nat`, or on `Int` that is one (`uncast?`), also that the normal form is not negative, that a
    quotient or a remainder is at most the dividend, and that a remainder is below a divisor that is
    not 0. -/
def nonlinearFacts (nonlinear : Std.HashSet Expr) : MetaM (List Expr) := do
  if nonlinear.isEmpty then return []
  -- a term on integers that is a natural number gets the bounds too
  let mut all := nonlinear
  for t in nonlinear do
    if (← whnfR (← inferType t)).isConstOf ``Int then
      if let some n ← uncast? t then all := all.insert n
  let ctx ← castContext [``Int.mul_comm, ``Int.mul_assoc, ``Int.mul_left_comm, ``Int.add_mul,
    ``Int.mul_add, ``Int.sub_mul, ``Int.mul_sub, ``Int.one_mul, ``Int.mul_one]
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

/-- Closes `g`, whose target is `False`, by `omega` with `facts`, in which every signed value and sign
    extension is a variable. `omega` proves by `rfl` which entry of its list of atoms an atom is, and
    there the kernel would unfold `signedValue` and compare a symbolic number with `2 ^ 127` by
    counting: a proof that does not end. So `omega` gets the facts with variables for these terms, and
    the proof is applied to them. -/
def omegaWithSigns (g : MVarId) (facts : List Expr) : MetaM Unit := g.withContext do
  let facts ← facts.toArray.filterMapM fun h => do
    let ty ← instantiateMVars (← inferType h)
    return if ← isProp ty then some (h, ty) else none
  -- the outermost ones: what is inside a signed value is not seen by `omega` anyway
  let found ← IO.mkRef (#[] : Array Expr)
  for (_, ty) in facts do
    ty.forEach' fun s => do
      if s.hasLooseBVars || !isSignAtom s then return true
      unless (← found.get).contains s do found.modify (·.push s)
      return false
  let signs ← found.get
  if signs.isEmpty then
    Lean.Elab.Tactic.Omega.omega (facts.toList.map (·.1)) g
    return
  let vars ← signs.mapIdxM fun i a => return (Name.mkSimple s!"s{i}", ← inferType a)
  let pf ← withLocalDeclsDND vars fun xs => do
    let abstracted (e : Expr) : Expr := e.replace fun s =>
      if isSignAtom s then (signs.idxOf? s).map (xs[·]!) else none
    let hyps := facts.mapIdx fun i (_, ty) => (Name.mkSimple s!"h{i}", abstracted ty)
    withLocalDeclsDND hyps fun hs => do
      let m ← mkFreshExprMVar (mkConst ``False)
      Lean.Elab.Tactic.Omega.omega hs.toList m.mvarId!
      mkLambdaFVars (xs ++ hs) (← instantiateMVars m)
  g.assign (mkAppN pf (signs ++ facts.map (·.1)))

/-- The dividend, the divisor and the value of the divisor, if `e` is a remainder by a positive literal,
    such as a field read from a word, on `Nat` or `Int`. Not for a sum, a difference or a product, such as
    a word put together from fields: `readMod` (`Ratsol.VC.Fields`) reads a field from one, and to take it
    apart here again can make `omega` run without end. -/
def remainder? (e : Expr) : Option (Expr × Expr × Nat) := do
  let (``HMod.hMod, #[.const t _, _, _, _, a, m]) := e.getAppFnArgs | none
  guard ((t == ``Nat || t == ``Int) && a.hasFVar)
  guard !([``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul].any a.isAppOf)
  let v ← Lean.Elab.Tactic.Omega.groundInt? m
  guard (v > 0)
  return (a, m, v.toNat)

/-- The terms of the sum `e`, as `omega` reads it, and whether one of them is multiplied by a literal. -/
partial def linearTerms (e : Expr) : List Expr × Bool :=
  let both (a b : Expr) : List Expr × Bool :=
    let (as, p) := linearTerms a
    let (bs, q) := linearTerms b
    (as ++ bs, p || q)
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``HSub.hSub, #[_, _, _, _, a, b]) => both a b
  | (``Neg.neg, #[_, _, a]) | (``Nat.cast, #[_, _, a]) => linearTerms a
  | (``HMul.hMul, #[_, _, _, _, a, b]) => ([e], a.hasFVar != b.hasFVar)
  | _ => ([e], false)

/-- Does the proposition `e` say that a term is related to a multiple of another one, as `b = a * 2`,
    `b ≤ a * 2` or `b = a + a` do, by itself or in a conjunction or disjunction? A negation does not
    count: `omega` makes an inequality of it, and only equations can keep it from ending. -/
partial def hasMultiple (e : Expr) : Bool :=
  match e.getAppFnArgs with
  | (``And, #[a, b]) | (``Or, #[a, b]) => hasMultiple a || hasMultiple b
  | (``Eq, #[_, a, b]) | (``LE.le, #[_, _, a, b]) | (``LT.lt, #[_, _, a, b])
  | (``GE.ge, #[_, _, a, b]) | (``GT.gt, #[_, _, a, b]) =>
    let (as, p) := linearTerms a
    let (bs, q) := linearTerms b
    let vars := (as ++ bs).filter (·.hasFVar)
    p || q || vars.eraseDups.length < vars.length
  | _ => false

theorem nat_eq_div_add {a m r : Nat} (h : r = a % m) : a = m * (a / m) + r := by
  rw [h, Nat.div_add_mod]

theorem int_eq_div_add {a m r : Int} (h : r = a % m) : a = m * (a / m) + r := by
  rw [h, Int.mul_ediv_add_emod]

theorem nat_div_div {a b c n : Nat} (h : b * c = n) : a / b / c = a / n := by
  rw [Nat.div_div_eq_div_mul, h]

theorem int_div_div {a b c n : Int} (hb : 0 ≤ b) (h : b * c = n) : a / b / c = a / n := by
  rw [Int.ediv_ediv_of_nonneg hb, h]

/-- For a dividend `a / b` with a positive literal `b`, and a divisor `c` with the value `v`: that
    `a / b / c` is the quotient of `a` by the literal `b * c`. -/
def quotientFact? (dividend c : Expr) (v : Nat) : MetaM (Option Expr) := do
  let (``HDiv.hDiv, #[.const t _, _, _, _, a, b]) := dividend.getAppFnArgs | return none
  let some w := Lean.Elab.Tactic.Omega.groundInt? b | return none
  unless w > 0 do return none
  let isNat := t == ``Nat
  let n := if isNat then mkNatLit (w.toNat * v) else mkIntLit (w * v)
  let h ← mkDecideProof (← mkEq (← mkAppM ``HMul.hMul #[b, c]) n)
  if isNat then return some (← mkAppOptM ``nat_div_div #[a, b, c, n, h])
  let hb ← mkDecideProof (← mkAppM ``LE.le #[mkIntLit 0, b])
  return some (← mkAppOptM ``int_div_div #[a, b, c, n, hb, h])

/-- `omegaWithSigns`, with a variable for each remainder by a literal in the facts, if one of the facts is
about a multiple (`hasMultiple`). The other goals do not need it, and those about a word with many
fields can take `omega` much longer with it.

`omega` reads `s % m` as `s - m * (s / m)`. For two fields of one word, the equation
`s / m = s % m * 2` is then `(2 * m + 1) * (s / m) = 2 * s`: no variable has the coefficient 1, and
the steps `omega` takes to get one do not end when `m` is large. So the first facts are
`s = m * (s / m) + r` and `r = s % m`, with a variable `r`. `omega` solves an equation for its first
variable with the coefficient 1, here `s`, and what is left in every other fact are the fields.

With two remainders of one word, the second equation has no `s` left and is solved for the remainder of
the first one. That should not be a field that another one is a multiple of, so the larger divisors
come first: `s % 2 ^ 128` is then given by the two fields of 64 bits in it. For a field in the middle of
a word, such as `s / 2 ^ 64 % 2 ^ 64`, a fact says that what is above it is `s / 2 ^ 128`
(`quotientFact?`). `omega` finds that by the bounds of the parts, but not when an equation has made one
of them a multiple of another. -/
def omegaWithFields (g : MVarId) (facts : List Expr) : MetaM Unit := g.withContext do
  let acc ← IO.mkRef (#[] : Array (Expr × Expr × Expr × Nat))
  let mut multiple := false
  for h in facts do
    let ty ← instantiateMVars (← inferType h)
    if ← isProp ty then
      multiple := multiple || hasMultiple ty
      ty.forEach' fun e => do
        if e.hasLooseBVars then return true
        if let some r := remainder? e then
          acc.modify fun rs => if rs.any (·.1 == e) then rs else rs.push (e, r)
        return true
  let rems := (← acc.get).insertionSort fun (_, _, _, v) (_, _, _, w) => v > w
  if !multiple || rems.isEmpty then
    omegaWithSigns g facts
    return
  let vars ← rems.mapIdxM fun i (e, _) => return (Name.mkSimple s!"r{i}", ← inferType e)
  let pf ← withLocalDeclsDND vars fun xs => do
    let eqs ← xs.mapIdxM fun i x => return (Name.mkSimple s!"e{i}", ← mkEq x rems[i]!.1)
    withLocalDeclsDND eqs fun hs => do
      let defs ← hs.mapIdxM fun i h => do
        let isNat := (← inferType xs[i]!).isConstOf ``Nat
        mkAppM (if isNat then ``nat_eq_div_add else ``int_eq_div_add) #[h]
      let quotients ← rems.filterMapM fun (_, a, c, v) => quotientFact? a c v
      let m ← mkFreshExprMVar (mkConst ``False)
      omegaWithSigns m.mvarId! (defs.toList ++ quotients.toList ++ hs.toList ++ facts)
      mkLambdaFVars (xs ++ hs) (← instantiateMVars m)
  g.assign (mkAppN pf (rems.map (·.1) ++ (← rems.mapM (mkEqRefl ·.1))))

/-- Closes `g` by `omega` with the local hypotheses and `facts`, or throws. -/
def omegaWith (g : MVarId) (facts : List Expr) : MetaM Unit := do
  let some g ← g.falseOrByContra | return
  g.withContext do
    let hyps := (← getLCtx).foldl (init := #[]) fun hs d =>
      if d.isImplementationDetail then hs else hs.push d.toExpr
    omegaWithFields g (hyps.toList ++ facts)

/-- A proof of `p` by `omega` with the local hypotheses and `facts`, or `none`. -/
def omegaProof? (p : Expr) (facts : List Expr) : MetaM (Option Expr) := do
  let s ← saveState
  try
    let m ← mkFreshExprMVar p
    omegaWith m.mvarId! facts
    return some (← instantiateMVars m)
  catch _ =>
    s.restore
    return none

/-- What `omega` is told of the signed values and sign extensions `atoms`. The same number is often
    written in two ways, as a field read from a word and as the argument written into it, and each
    atom whose sign is to be told apart doubles the cases. So an atom whose number is equal to that of
    an earlier one, by `omega` with the facts `bounds`, is given as equal to it, and only the first of
    them by the sign. -/
def signFacts (atoms bounds : List Expr) : MetaM (List Expr) := do
  let mut firsts : Array Expr := #[]
  let mut out := []
  for a in atoms do
    let mut found := false
    for b in firsts do
      unless a.appFn! == b.appFn! do continue
      if let some h ← omegaProof? (← mkEq a.appArg! b.appArg!) bounds then
        out := (← mkCongrArg a.appFn! h) :: out
        found := true
        break
    unless found do
      if let some h ← signProof? a then
        firsts := firsts.push a
        out := h :: out
  return out

/-- Closes `g` by `omega` with the local hypotheses, the bounds of the atoms, the normal forms of the
    nonlinear terms and powers, and what defines the roots and logarithms. Returns `false`, and leaves
    the state as it was, if `omega` fails. Signed values and sign extensions are first left as they are, and then given
    their values (`signFacts`), for each part of a conjunction by itself: `omega` would try the cases
    of every part together. -/
partial def vcOmega (g : MVarId) : MetaM Bool := g.withContext do
  let s ← saveState
  let acc ← IO.mkRef ({} : Terms)
  let run (useSigns : Bool) : MetaM Unit := do
    let some g ← g.falseOrByContra | return
    g.withContext do
      let hyps := (← getLCtx).foldl (init := #[]) fun hs d =>
        if d.isImplementationDetail then hs else hs.push d.toExpr
      acc.set {}
      collectTerms (← g.getType) acc
      let defining ← definingFacts acc
      let terms ← acc.get
      let facts := defining ++ (← boundFacts terms.atoms) ++ (← powerFacts terms.powers)
        ++ (← nonlinearFacts terms.nonlinear)
      let signs ← if useSigns then signFacts terms.signs.toList facts else pure []
      omegaWithFields g (hyps.toList ++ facts ++ signs)
  try
    run false
    return true
  catch _ => s.restore
  if (← acc.get).signs.isEmpty then return false
  if (← instantiateMVars (← g.getType)).consumeMData.isAppOfArity ``And 2 then
    let parts ← g.apply (mkConst ``And.intro)
    if ← parts.allM vcOmega then return true
    s.restore
    return false
  try
    run true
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
