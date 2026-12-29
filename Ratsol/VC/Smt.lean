import Ratsol.Spec.Term
import Ratsol.Ghost.Sum
import Ratsol.Layout.MemberSlot
import Ratsol.Layout.NestedMapping
import Ratsol.Abi.Types

/-!
# An open goal as an SMT query

When `vc_meets` leaves a goal open, the goal is a path through the code on which it could not show
that the call does what the specification asks. A model of its hypotheses and of the negation of its
conclusion would describe a call that may be a counterexample. `query` writes that as an SMT-LIB
script for a solver, on mathematical integers with the bounds of the values written out (`x < 2^256`
for a word, `x < 2^160` for an address), and names the constants a model must give values to: the
caller, `msg.value`, the arguments, the words of the storage before the call that the goal reads (by
slot, or by mapping entry with the constants of its keys: one, or more for a mapping inside a
mapping) and witnesses for a `forall` in the conclusion.

Nothing here is trusted. A model is only a candidate: the program that reads it builds the call
from the named constants and replays it on the semantics (`Ratsol.Replay.replay`), which decides
whether it is a counterexample. So the encoding may lose information, as long as it keeps every
real counterexample a model: an expression it does not know becomes an uninterpreted constant
(the same expression, the same constant), and a hypothesis it cannot express, such as one with a
quantifier, constrains nothing.

What it knows:

- numbers (`Nat`, `Int`): literals, `+`, `-` (truncated at 0 on `Nat`), `*`, `/` and `%` (with
  Lean's results for a zero divisor), `^` of literals and of a literal power of two, casts,
  `Int.toNat`, `if`, and the specification's `c ? a : b`; `Nat.sqrt`, as the number whose square
  is the last one up to its argument, and `Nat.log2` likewise by powers of two; a bitwise `&&&` with a mask `2^k - 1`, a `|||` of disjoint bit ranges
  (a packed field) and shifts by a literal, as remainder, sum, division and multiplication;
- the integer a number of `N` bits stands for in two's complement (`signedValue N x`) and the word that
  stands for the same integer (`signExtend N x`), by the sign: `x` itself below `2 ^ (N - 1)`;
- words (`UInt256`): `ofNat` and `toNat`, as the number modulo `2^256`; addresses (`Fin.val`);
- storage: `slotWord σ k`, the word in slot `k` of the storage before the call, as the
  application of an uninterpreted function `sw` to the slot; `mappingSlot p k` as an uninterpreted
  function `ms`, with the collision freedom the theorem assumes (`MappingSlotsInjective n`) stated
  for the slots the goal mentions; for an entry `m[a][b]` of a mapping inside a mapping, whose slot is
  not one of those, more than the theorem assumes: it collides with no slot the goal mentions. The
  theorem says so only of the entries the specification names (`NestedSlotApart`,
  `NestedSlotsDistinct`), but the replay computes keccak256, so a model in which any other entry
  collides would be no counterexample. A member of a struct `m[k]` is at its position after the slot of
  `m[k]`, and for structs of `w` slots (`MemberSlotsInjective n w`) every two entries are at least `w`
  slots apart, and none reaches past the last slot;
- sums over a mapping (`mappingSum`): before the call, a constant at least the sum of the distinct
  address-keyed entries of the mapping the goal reads (a model gives its value, and the program
  that reads the model adds entries for other addresses to make up the rest); after the call's
  writes, the sum before plus what each write to an entry of the mapping adds, the word written
  less the word it replaces (a write to a static slot, to another mapping's entry or to an entry
  `m[a][b]` adds nothing, and one the collision freedom says nothing of adds an unknown amount);
- propositions: `True`, `False`, `∧`, `∨`, `¬`, `→`, `↔`, `=` and `≠` on numbers, words, the
  bytes of words, addresses and `Bool`, the orders on numbers, `if`;
- the ghost variables' values before the call, which a model gives;
- in the conclusion, `∀ x, P x`: a model gives a value to `x` for which `P x` fails, a witness;
  and the returned word `∃ res < B, v.toByteArray = (UInt256.ofNat res).toByteArray ∧ Q res`
  (without `∧ Q res` for a function with no `ensures`), whose only candidate is `v`, or `v / K` for
  the word `K * res` of a `bytesN`, or the low `N` bits of `v` for the word `signExtend N res` of an
  `intN`.
-/

namespace Ratsol.VC.Smt

open Lean Meta

/-- Where a storage word the goal reads lives. -/
inductive Place where
  /-- The slot `n`. -/
  | slot (n : Nat)
  /-- An entry of the mapping at slot `p`, whose keys are the constants `keys`, the outermost
      first: one key for an entry of the mapping itself, more for an entry of a mapping inside it
      (`m[k₁][k₂]` has the keys `k₁` and `k₂`). -/
  | entry (p : Nat) (keys : List String)
  /-- The `i`-th slot of a struct in the mapping at slot `p`, whose key is the constant `key`. -/
  | member (p : Nat) (key : String) (i : Nat)
  deriving Repr, DecidableEq

/-- An SMT query for one open goal, and what the constants of its models stand for. -/
structure Query where
  /-- The SMT-LIB script: declarations, assertions, `(check-sat)` and `(get-value ...)` of every
      named constant. -/
  script : String
  caller : Option String
  value : Option String
  /-- One constant per argument, in the order of the parameters (`none` if the goal does not
      mention it). -/
  args : List (Option String)
  /-- The words of the storage before the call the goal reads, with their constants. -/
  storage : List (Place × String)
  /-- Constants for the variables of a `forall` in the conclusion. -/
  witnesses : List String
  /-- One constant per ghost variable, in the order they are declared (`none` if the goal has no
      such variable). -/
  ghosts : List (Option String) := []
  /-- The sums over a mapping before the call, by the slot of the mapping, with their constants. -/
  sums : List (Nat × String) := []
  /-- The size of the calldata and its first 4 bytes, for a call to `fallback`. -/
  calldataSize : Option String := none
  selector : Option String := none
  /-- The contract's address (`none` if the goal is about one address only). -/
  self : Option String := none
  /-- The values of the immutables the goal reads, by the word that names each, with their
      constants. -/
  immutables : List (Nat × String) := []
  deriving Repr, DecidableEq

/-- The roles of the call's values in a goal of `vc_meets`, by the names it gives them. -/
structure Roles where
  storage : Name := `σ
  caller : Name := `caller
  value : Name := `value
  args : List Name
  ghosts : List Name := []
  calldataSize : Name := `calldataSize
  selector : Name := `selector
  self : Name := `self
  immutables : Name := `immutables

structure State where
  /-- Next fresh constant. -/
  next : Nat := 0
  decls : Array String := #[]
  asserts : Array String := #[]
  /-- Constants for local variables. -/
  fvars : Std.HashMap FVarId String := {}
  /-- Constants for expressions the encoding does not know, so that the same expression gets the
      same constant. -/
  atoms : Std.HashMap Expr String := {}
  /-- The storage reads and their places. -/
  reads : Array (Place × String) := #[]
  /-- `ms p k` constants: the encodings of `p` and `k`, the constant, and whether `p` is itself the
      slot of an entry, as for `m[a][b]`. -/
  slots : Array (String × String × String × Bool) := #[]
  /-- `n`, if the goal has the hypothesis `MappingSlotsInjective n`. -/
  slotCount : Option Nat := none
  /-- `w`, if the goal has the hypothesis `MemberSlotsInjective n w`. -/
  entrySlots : Nat := 1
  /-- The storage before the call, the local variable with the name `Roles.storage`, if any. -/
  storage : Option FVarId := none
  /-- The values of the immutables, the local variable with the name `Roles.immutables`, if any, and
      the words read from it. -/
  immutables : Option FVarId := none
  immutableReads : Array (Nat × String) := #[]
  usesSw : Bool := false
  usesMs : Bool := false
  witnesses : Array String := #[]
  /-- The constants of the sums over the mapping at each slot before the call. -/
  sums : Array (Nat × String) := #[]

/-- The solver is asked for `2 ^ e` only for `e` below this. -/
def maxExponent : Nat := 4096

abbrev M := ReaderT Roles (StateT State MetaM)

def two256 : Nat := 2 ^ 256
def two160 : Nat := 2 ^ 160

/-- `2 ^ e` for `0 ≤ e < maxExponent`, by cvc5's `int.pow2`. The remainder keeps the exponent small
    whatever the solver tries for `e`: it gives up on a power it cannot write down. -/
def pow2 (e : String) : String := s!"(int.pow2 (mod {e} {maxExponent}))"

def numeral (n : Int) : String := if n < 0 then s!"(- {-n})" else toString n

/-- A fresh constant of `sort` (`Int` or `Bool`), with the bounds `0 ≤ c` if `lo` and `c < hi`. -/
def fresh (sort : String) (lo : Bool := false) (hi : Option Nat := none) : M String := do
  let s ← get
  let c := s!"v{s.next}"
  let mut decls := s.decls.push s!"(declare-const {c} {sort})"
  if lo then decls := decls.push s!"(assert (>= {c} 0))"
  if let some b := hi then decls := decls.push s!"(assert (< {c} {b}))"
  set { s with next := s.next + 1, decls }
  return c

def assertSmt (a : String) : M Unit :=
  modify fun s => { s with asserts := s.asserts.push s!"(assert {a})" }

/-- The constant for an expression the encoding does not know. -/
def atom (e : Expr) (sort : String) (lo : Bool := false) (hi : Option Nat := none) : M String := do
  let e ← instantiateMVars e
  if let some c := (← get).atoms[e]? then return c
  let c ← fresh sort lo hi
  modify fun s => { s with atoms := s.atoms.insert e c }
  return c

/-- The value of a closed natural number expression built from literals with `+`, `-`, `*` and
    `^`. -/
partial def natLit? (e : Expr) : MetaM (Option Nat) := do
  if let some n ← getNatValue? e then return some n
  let e := e.consumeMData
  let bin (f : Nat → Nat → Nat) (a b : Expr) : MetaM (Option Nat) := do
    match ← natLit? a, ← natLit? b with
    | some x, some y => return some (f x y)
    | _, _ => return none
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[.const ``Nat _, _, _, _, a, b]) => bin (· + ·) a b
  | (``HSub.hSub, #[.const ``Nat _, _, _, _, a, b]) => bin (· - ·) a b
  | (``HMul.hMul, #[.const ``Nat _, _, _, _, a, b]) => bin (· * ·) a b
  | (``HPow.hPow, #[.const ``Nat _, .const ``Nat _, _, _, a, b]) =>
    match ← natLit? a, ← natLit? b with
    | some x, some k => return if Ratsol.Spec.powerFits x k then some (x ^ k) else none
    | _, _ => return none
  -- the exponent of a specification's `**`
  | (``Int.toNat, #[i]) =>
    match i.consumeMData.getAppFnArgs with
    | (``Nat.cast, #[_, _, n]) => natLit? n
    | _ => return (← getIntValue? i).map Int.toNat
  | _ => return none

/-- `k` if `n = 2 ^ k`. -/
def log2? (n : Nat) : Option Nat :=
  let k := Nat.log2 n
  if 2 ^ k = n then some k else none

def isConst (t : Expr) (n : Name) : Bool := t.consumeMData.isConstOf n

/-- The constant of a local variable whose values are `0 ≤ x < hi` (or unbounded for `Int`). -/
def varConst (fv : FVarId) (sort : String) (lo : Bool) (hi : Option Nat) : M String := do
  if let some c := (← get).fvars[fv]? then return c
  let c ← fresh sort lo hi
  modify fun s => { s with fvars := s.fvars.insert fv c }
  return c

/-- The bound of `Fin n` for a literal `n` (after unfolding `AccountAddress.size`). -/
def finBound? (t : Expr) : MetaM (Option Nat) := do
  let t ← whnfR t
  match t.getAppFnArgs with
  | (``Fin, #[n]) => natLit? (← whnf n)
  | _ => return none

/-- The bits of a number that can be 1: those of `mask` below bit 512, and those from bit 512 on if
    `high`. -/
structure Bits where
  mask : Nat
  high : Bool

namespace Bits

def width : Nat := 512

/-- Any bit from `j` on. -/
def from_ (j : Nat) : Bits := ⟨2 ^ width - 2 ^ min j width, true⟩

/-- Any bit below `k`. -/
def below (k : Nat) : Bits := if k ≤ width then ⟨2 ^ k - 1, false⟩ else from_ 0

def disjoint (a b : Bits) : Bool := a.mask &&& b.mask == 0 && !(a.high && b.high)

def shiftLeft (a : Bits) (k : Nat) : Bits :=
  if k > width then from_ width
  else
    let m := a.mask <<< k
    ⟨m % 2 ^ width, a.high || m ≥ 2 ^ width⟩

def shiftRight (a : Bits) (k : Nat) : Bits :=
  -- bits from 512 on can move into the last `k` places
  if a.high then ⟨(a.mask >>> k) ||| (from_ (width - k)).mask, true⟩ else ⟨a.mask >>> k, false⟩

/-- The number of zeros `n` ends with in binary, for `n ≠ 0`. -/
def zeros (n : Nat) : Nat := ((List.range width).takeWhile fun i => n % 2 ^ (i + 1) = 0).length

end Bits

/-- The bits of `e` that can be 1, read from the form of `e`: literals, and sums, `|||`, `&&&`,
    shifts, products, quotients and remainders of such numbers by literals; words, and variables
    with a hypothesis `x < n` for a literal `n`. -/
partial def bitsOf (e : Expr) : MetaM Bits := do
  let e := e.consumeMData
  if let some n ← natLit? e then
    return if n < 2 ^ Bits.width then ⟨n, false⟩ else .from_ 0
  let mul (a : Expr) (n : Nat) : MetaM Bits := do
    if n = 0 then return ⟨0, false⟩
    match log2? n with
    | some k => return (← bitsOf a).shiftLeft k
    | none => return .from_ (Bits.zeros n)
  if e.isFVar then
    for d in ← getLCtx do
      let (``LT.lt, #[_, _, x, n]) := (← instantiateMVars d.type).getAppFnArgs | continue
      unless x.consumeMData == e do continue
      if let some (n + 1) ← natLit? n then return .below (if n = 0 then 0 else Nat.log2 n + 1)
    return .from_ 0
  match e.getAppFnArgs with
  | (``Ratsol.Spec.slotWord, #[_, _]) | (``EvmYul.UInt256.toNat, #[_]) => return .below 256
  | (``HMod.hMod, #[.const ``Nat _, _, _, _, a, b]) =>
    match ← natLit? b with
    | some 0 | none => return .from_ 0
    | some n => match log2? n with
      | some k => if k ≤ Bits.width then return ⟨(← bitsOf a).mask % 2 ^ k, false⟩ else bitsOf a
      | none => return .below (Nat.log2 n + 1)
  | (``HDiv.hDiv, #[.const ``Nat _, _, _, _, a, b]) =>
    match (← natLit? b).bind log2? with
    | some k => return (← bitsOf a).shiftRight k
    | none => return .from_ 0
  | (``HMul.hMul, #[.const ``Nat _, _, _, _, a, b]) =>
    match ← natLit? b, ← natLit? a with
    | some n, _ => mul a n
    | _, some n => mul b n
    | _, _ => return .from_ 0
  | (``HShiftLeft.hShiftLeft, #[.const ``Nat _, _, _, _, a, b]) =>
    match ← natLit? b with
    | some k => return (← bitsOf a).shiftLeft k
    | none => return .from_ 0
  | (``HShiftRight.hShiftRight, #[.const ``Nat _, _, _, _, a, b]) =>
    match ← natLit? b with
    | some k => return (← bitsOf a).shiftRight k
    | none => return .from_ 0
  | (``HAdd.hAdd, #[.const ``Nat _, _, _, _, a, b]) =>
    let a ← bitsOf a
    let b ← bitsOf b
    -- without a common bit nothing carries
    if a.disjoint b then return ⟨a.mask ||| b.mask, a.high || b.high⟩
    let m := a.mask ||| b.mask
    return if m = 0 then .from_ Bits.width else .from_ (Bits.zeros m)
  | (``HOr.hOr, #[.const ``Nat _, _, _, _, a, b]) =>
    let a ← bitsOf a
    let b ← bitsOf b
    return ⟨a.mask ||| b.mask, a.high || b.high⟩
  | (``HAnd.hAnd, #[.const ``Nat _, _, _, _, a, b]) =>
    let a ← bitsOf a
    let b ← bitsOf b
    return ⟨a.mask &&& b.mask, a.high && b.high⟩
  | _ => return .from_ 0

/-- The number `x` (an SMT term) of `bits` bits, `offset` added if its highest bit is set. -/
def bySign (bits : Nat) (x : String) (offset : Int) : String :=
  s!"(let ((x {x})) (ite (< x {2 ^ (bits - 1)}) x (+ x {numeral offset})))"

mutual
/-- A natural number, as an SMT integer. -/
partial def natE (e : Expr) : M String := do
  let e := e.consumeMData
  if let some n ← natLit? e then return numeral n
  if let .fvar fv := e then return ← varConst fv "Int" true none
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[.const ``Nat _, _, _, _, a, b]) => return s!"(+ {← natE a} {← natE b})"
  | (``HMul.hMul, #[.const ``Nat _, _, _, _, a, b]) => return s!"(* {← natE a} {← natE b})"
  | (``HSub.hSub, #[.const ``Nat _, _, _, _, a, b]) =>
    let a ← natE a
    let b ← natE b
    return s!"(ite (>= {a} {b}) (- {a} {b}) 0)"
  | (``HDiv.hDiv, #[.const ``Nat _, _, _, _, a, b]) =>
    let a ← natE a
    match ← natLit? b with
    | some 0 => return "0"
    | some d => return s!"(div {a} {d})"
    | none =>
      let b ← natE b
      return s!"(ite (= {b} 0) 0 (div {a} {b}))"
  | (``HMod.hMod, #[.const ``Nat _, _, _, _, a, b]) =>
    let a ← natE a
    match ← natLit? b with
    | some 0 => return a
    | some d => return s!"(mod {a} {d})"
    | none =>
      let b ← natE b
      return s!"(ite (= {b} 0) {a} (mod {a} {b}))"
  | (``HAnd.hAnd, #[.const ``Nat _, _, _, _, a, b]) =>
    let mask (x : Expr) : MetaM (Option Nat) := return (← natLit? x).bind (log2? <| · + 1)
    match ← mask b, ← mask a with
    | some k, _ => return s!"(mod {← natE a} {2 ^ k})"
    | _, some k => return s!"(mod {← natE b} {2 ^ k})"
    | _, _ => atom e "Int" true
  | (``HOr.hOr, #[.const ``Nat _, _, _, _, a, b]) =>
    -- `solc` writes a packed field with `or` of disjoint bit ranges: then it is a sum
    if (← bitsOf a).disjoint (← bitsOf b) then return s!"(+ {← natE a} {← natE b})"
    else atom e "Int" true
  | (``HShiftRight.hShiftRight, #[.const ``Nat _, _, _, _, a, b]) =>
    match ← natLit? b with
    | some k => return s!"(div {← natE a} {2 ^ k})"
    | none => atom e "Int" true
  | (``HShiftLeft.hShiftLeft, #[.const ``Nat _, _, _, _, a, b]) =>
    match ← natLit? b with
    | some k => return s!"(* {← natE a} {2 ^ k})"
    | none => atom e "Int" true
  | (``Fin.val, #[n, x]) =>
    let hi ← natLit? (← whnf n)
    match x.consumeMData with
    | .fvar fv => varConst fv "Int" true hi
    | x => match x.getAppFnArgs with
      | (``EvmYul.UInt256.val, #[u]) => wordE u
      | _ => atom e "Int" true hi
  | (``EvmYul.UInt256.toNat, #[u]) => wordE u
  | (``Int.toNat, #[i]) =>
    let i ← intE i
    return s!"(ite (>= {i} 0) {i} 0)"
  | (``ite, #[_, c, _, a, b]) => return s!"(ite {← propE c} {← natE a} {← natE b})"
  | (``Ratsol.Abi.signExtend, #[bits, x]) =>
    match ← natLit? bits with
    | some n => return bySign n (← natE x) (2 ^ 256 - 2 ^ n)
    | none => atom e "Int" true
  | (``Bool.toNat, #[b]) => return s!"(ite {← boolE b} 1 0)"
  | (``Nat.sqrt, #[a]) =>
    if let some r := (← get).atoms[← instantiateMVars e]? then return r
    let a ← natE a
    let r ← atom e "Int" true
    assertSmt s!"(<= (* {r} {r}) {a})"
    assertSmt s!"(< {a} (* (+ {r} 1) (+ {r} 1)))"
    return r
  | (``Nat.log2, #[a]) =>
    if let some r := (← get).atoms[← instantiateMVars e]? then return r
    let a ← natE a
    let r ← atom e "Int" true
    assertSmt s!"(=> (< {a} {two256}) (< {r} 256))"
    assertSmt s!"(=> (= {a} 0) (= {r} 0))"
    assertSmt s!"(=> (and (> {a} 0) (< {r} {maxExponent})) (and (<= {pow2 r} {a}) (< {a} (* 2 {pow2 r}))))"
    return r
  | (``HPow.hPow, #[.const ``Nat _, .const ``Nat _, _, _, a, k]) =>
    let some b ← natLit? a | atom e "Int" true
    let some p ← powE? b k | atom e "Int" true
    return p
  | (``Ratsol.Spec.slotWord, #[σ, k]) => slotRead e σ k
  | (``Ratsol.Ghost.mappingSum, #[w, p]) => sumE e w p
  | _ => atom e "Int" true

/-- An integer. -/
partial def intE (e : Expr) : M String := do
  let e := e.consumeMData
  if let some n ← getIntValue? e then return numeral n
  if let .fvar fv := e then return ← varConst fv "Int" false none
  match e.getAppFnArgs with
  | (``Nat.cast, #[_, _, n]) | (``NatCast.natCast, #[_, _, n]) | (``Int.ofNat, #[n]) => natE n
  | (``HAdd.hAdd, #[.const ``Int _, _, _, _, a, b]) => return s!"(+ {← intE a} {← intE b})"
  | (``HSub.hSub, #[.const ``Int _, _, _, _, a, b]) => return s!"(- {← intE a} {← intE b})"
  | (``HMul.hMul, #[.const ``Int _, _, _, _, a, b]) => return s!"(* {← intE a} {← intE b})"
  | (``Neg.neg, #[.const ``Int _, _, a]) => return s!"(- {← intE a})"
  | (``HDiv.hDiv, #[.const ``Int _, _, _, _, a, b]) =>
    let a ← intE a
    let b ← intE b
    return s!"(ite (= {b} 0) 0 (div {a} {b}))"
  | (``HMod.hMod, #[.const ``Int _, _, _, _, a, b]) =>
    let a ← intE a
    let b ← intE b
    return s!"(ite (= {b} 0) {a} (mod {a} {b}))"
  | (``HPow.hPow, #[.const ``Int _, .const ``Nat _, _, _, a, b]) =>
    match ← getIntValue? a, ← natLit? b with
    | some x, some k => if Ratsol.Spec.powerFits x k then return numeral (x ^ k) else atom e "Int"
    | some (.ofNat x), none =>
      let some p ← powE? x b | atom e "Int" true
      return p
    | _, _ => atom e "Int"
  | (``ite, #[_, c, _, a, b]) => return s!"(ite {← propE c} {← intE a} {← intE b})"
  | (``Ratsol.Math.signedValue, #[bits, x]) =>
    match ← natLit? bits with
    | some n => return bySign n (← natE x) (-(2 ^ n))
    | none => atom e "Int"
  | (``Ratsol.Spec.cond, #[c, a, b]) => return s!"(ite {← propE c} {← intE a} {← intE b})"
  | _ => atom e "Int"

/-- `b ^ k` for a power of two `b`, if the exponent of 2 is below `maxExponent`, and an unknown number
    otherwise. Other powers are not expressed. -/
partial def powE? (b : Nat) (k : Expr) : M (Option String) := do
  let some j := log2? b | return none
  let k ← natE k
  let e := if j = 1 then k else s!"(* {j} {k})"
  let large ← fresh "Int" true
  return some s!"(ite (< {e} {maxExponent}) {pow2 e} {large})"

/-- A word, as the number it is (`0 ≤ x < 2^256`). -/
partial def wordE (e : Expr) : M String := do
  let e := e.consumeMData
  if let .fvar fv := e then return ← varConst fv "Int" true (some two256)
  match e.getAppFnArgs with
  | (``EvmYul.UInt256.ofNat, #[t]) =>
    match ← natLit? t with
    | some n => return numeral (n % two256)
    | none => return s!"(mod {← natE t} {two256})"
  | (``Ratsol.Layout.mappingSlot, #[p, k]) => mappingSlotE e p k
  | (``Ratsol.Layout.memberSlot, #[p, k, i]) =>
    let some i ← natLit? i | atom e "Int" true (some two256)
    return s!"(+ {← mappingSlotE (mkApp2 (mkConst ``Ratsol.Layout.mappingSlot) p k) p k} {i})"
  | _ => atom e "Int" true (some two256)

/-- The literal slot of the mapping and the keys, the outermost first, if `k` is the slot of an
    entry of a mapping at a literal slot, or of a mapping inside it: `mappingSlot (ofNat p) k₁`,
    `mappingSlot (mappingSlot (ofNat p) k₁) k₂`, and so on. -/
partial def entryPath? (k : Expr) : MetaM (Option (Nat × List Expr)) := do
  match k.consumeMData.getAppFnArgs with
  | (``Ratsol.Layout.mappingSlot, #[p, key]) =>
    match p.consumeMData.getAppFnArgs with
    | (``EvmYul.UInt256.ofNat, #[t]) => return (← natLit? t).map fun n => (n % two256, [key])
    | _ => return (← entryPath? p).map fun (n, keys) => (n, keys ++ [key])
  | _ => return none

/-- `mappingSlot p k`: the constant of an application of `ms`, the uninterpreted slot function. -/
partial def mappingSlotE (e p k : Expr) : M String := do
  if let some c := (← get).atoms[e]? then return c
  let nested := p.consumeMData.isAppOfArity ``Ratsol.Layout.mappingSlot 2
  let p ← wordE p
  let k ← wordE k
  let m ← fresh "Int" true (some two256)
  modify fun st => { st with atoms := st.atoms.insert e m, usesMs := true }
  modify fun st => { st with slots := st.slots.push (p, k, m, nested) }
  assertSmt s!"(= {m} (ms {p} {k}))"
  return m

/-- `slotWord σ k`: if `σ` is the storage before the call, a read of it, the application of `sw`,
    the uninterpreted storage, to the slot; its place is recorded if it is a literal slot or an
    entry of a mapping at a literal slot (`entryPath?`). If `σ` is the values of the immutables, a
    constant for the one named by the literal `k`. -/
partial def slotRead (e σ k : Expr) : M String := do
  if let (.fvar fv, some imms) := (σ.consumeMData, (← get).immutables) then
    if fv == imms then
      if let (``EvmYul.UInt256.ofNat, #[t]) := k.consumeMData.getAppFnArgs then
        if let some n ← natLit? t then
          if let some (_, c) := (← get).immutableReads.find? (·.1 == n) then return c
          let c ← fresh "Int" true (some two256)
          modify fun s => { s with immutableReads := s.immutableReads.push (n, c) }
          return c
  let isPre := match σ.consumeMData, (← get).storage with
    | .fvar fv, some pre => fv == pre
    | _, _ => false
  unless isPre do return ← atom e "Int" true (some two256)
  if let some c := (← get).atoms[e]? then return c
  let slot ← wordE k
  let place? : Option Place ← match k.consumeMData.getAppFnArgs with
    | (``EvmYul.UInt256.ofNat, #[t]) => pure ((← natLit? t).map fun n => .slot (n % two256))
    | f =>
      let keyConst (key : Expr) : M String := do
        let c ← fresh "Int" true (some two256)
        assertSmt s!"(= {c} {← wordE key})"
        return c
      if let (``Ratsol.Layout.memberSlot, #[p, key, i]) := f then
        match ← entryPath? (mkApp2 (mkConst ``Ratsol.Layout.mappingSlot) p key), ← natLit? i with
        | some (p, [key]), some i => pure (some (.member p (← keyConst key) i))
        | _, _ => pure none
      else match ← entryPath? k with
      | some (p, keys) => pure (some (.entry p (← keys.mapM keyConst)))
      | none => pure none
  let w ← fresh "Int" true (some two256)
  modify fun s => { s with atoms := s.atoms.insert e w, usesSw := true }
  assertSmt s!"(= {w} (sw {slot}))"
  if let some place := place? then
    modify fun s => { s with reads := s.reads.push (place, w) }
  return w

/-- Is `st` the storage before the call? -/
partial def isPreStorage (st : Expr) : M Bool := do
  let some pre := (← get).storage | return false
  if let .fvar fv := st.consumeMData then return fv == pre
  withTransparency .default <| isDefEq st (mkFVar pre)

/-- The constant of the sum over the mapping at slot `p` before the call. -/
partial def sumBefore (p : Nat) : M String := do
  if let some (_, c) := (← get).sums.find? (·.1 == p) then return c
  let c ← fresh "Int" true
  modify fun s => { s with sums := s.sums.push (p, c) }
  return c

/-- The account `a` after writes: the account they start from, and each write's slot and word,
    the first first. -/
partial def writesOf (a : Expr) (acc : List (Expr × Expr) := []) : Expr × List (Expr × Expr) :=
  let a := a.consumeMData
  if a.isAppOfArity ``EvmYul.Account.updateStorage 4 then
    writesOf (a.getArg! 1) ((a.getArg! 2, a.getArg! 3) :: acc)
  else (a, acc)

/-- `mappingSum w p`, the sum over the mapping at the literal slot `p` of the storage `w` reads: the
    sum before the call, or after writes to it, that sum and what each write adds. -/
partial def sumE (e w pE : Expr) : M String := do
  let some p ← natLit? pE | atom e "Int" true
  let (``Ratsol.Spec.slotWord, #[st]) := w.consumeMData.getAppFnArgs | atom e "Int" true
  if ← isPreStorage st then return ← sumBefore p
  -- `a.storage` is `a.toPersistentAccountState.storage`
  let (``EvmYul.PersistentAccountState.storage, #[τ, ps]) := st.consumeMData.getAppFnArgs
    | atom e "Int" true
  let (``EvmYul.Account.toPersistentAccountState, #[τ', a]) := ps.consumeMData.getAppFnArgs
    | atom e "Int" true
  let (base, writes) := writesOf a
  if writes.isEmpty then return ← atom e "Int" true
  let baseSt := mkApp2 st.consumeMData.getAppFn τ (mkApp2 ps.consumeMData.getAppFn τ' base)
  unless ← isPreStorage baseSt do return ← atom e "Int" true
  let some pre := (← get).storage | atom e "Int" true
  let n := (← get).slotCount.getD 0
  let mut total ← sumBefore p
  -- the earlier writes' slots and words, the latest first
  let mut done : List (String × String) := []
  for (k, v) in writes do
    let slot ← wordE k
    let word ← wordE v
    -- the word the write replaces: the latest earlier write to the same slot, or the storage before
    let atStart ← slotRead (mkApp2 (mkConst ``Ratsol.Spec.slotWord) (mkFVar pre) k) (mkFVar pre) k
    let before := done.reverse.foldl (init := atStart)
      fun acc (s', w') => s!"(ite (= {slot} {s'}) {w'} {acc})"
    let added ← match k.consumeMData.getAppFnArgs with
      | (``Ratsol.Layout.mappingSlot, #[q, x]) =>
        match q.consumeMData.getAppFnArgs with
        | (``EvmYul.UInt256.ofNat, #[qE]) =>
          match ← natLit? qE with
          | some q =>
            let x ← wordE x
            if q == p then
              -- an entry of the mapping, for an address; for another key the hypothesis says
              -- nothing of the slot
              pure s!"(ite (< {x} {two160}) (- {word} {before}) {← fresh "Int"})"
            else if q < n then pure s!"(ite (< {x} {two160}) 0 {← fresh "Int"})"
            else fresh "Int"
          | none => fresh "Int"
        -- an entry of a mapping inside a mapping
        | (``Ratsol.Layout.mappingSlot, _) => pure "0"
        | _ => fresh "Int"
      -- a member of a struct, in a slot after the first
      | (``Ratsol.Layout.memberSlot, _) => pure "0"
      | (``EvmYul.UInt256.ofNat, #[jE]) =>
        match ← natLit? jE with
        | some j => if j < n then pure "0" else fresh "Int"
        | none => fresh "Int"
      | _ => fresh "Int"
    total := s!"(+ {total} {added})"
    -- a later write reads the slot through the ones before it, the latest first
    done := (slot, word) :: done
  return total

/-- An address, as the number it is. -/
partial def finE (e : Expr) : M String := do
  let e := e.consumeMData
  let hi ← finBound? (← inferType e)
  if let .fvar fv := e then return ← varConst fv "Int" true hi
  atom e "Int" true hi

/-- A `Bool`. -/
partial def boolE (e : Expr) : M String := do
  let e := e.consumeMData
  if let .fvar fv := e then return ← varConst fv "Bool" false none
  match e.getAppFnArgs with
  | (``Bool.true, #[]) => return "true"
  | (``Bool.false, #[]) => return "false"
  | (``Decidable.decide, #[p, _]) => propE p
  | (``not, #[a]) => return s!"(not {← boolE a})"
  | (``and, #[a, b]) => return s!"(and {← boolE a} {← boolE b})"
  | (``or, #[a, b]) => return s!"(or {← boolE a} {← boolE b})"
  | _ => atom e "Bool"

/-- An equation between two values of type `t`. -/
partial def eqE (t a b : Expr) : M String := do
  let t ← whnfR t
  if isConst t ``Nat then return s!"(= {← natE a} {← natE b})"
  if isConst t ``Int then return s!"(= {← intE a} {← intE b})"
  if isConst t ``EvmYul.UInt256 then return s!"(= {← wordE a} {← wordE b})"
  -- the bytes of two words are equal when the words are (`Ratsol.Yul.toByteArray_inj`)
  if let (``EvmYul.UInt256.toByteArray, #[v]) := a.consumeMData.getAppFnArgs then
    if let (``EvmYul.UInt256.toByteArray, #[w]) := b.consumeMData.getAppFnArgs then
      return s!"(= {← wordE v} {← wordE w})"
  if isConst t ``Bool then return s!"(= {← boolE a} {← boolE b})"
  if t.isAppOf ``Fin then return s!"(= {← finE a} {← finE b})"
  atom (mkApp3 (.const ``Eq [← getLevel t]) t a b) "Bool"

/-- An order between two numbers of type `t`: `op` is `<` or `<=`. -/
partial def ordE (op : String) (t a b : Expr) (e : Expr) : M String := do
  let t ← whnfR t
  if isConst t ``Nat then return s!"({op} {← natE a} {← natE b})"
  if isConst t ``Int then return s!"({op} {← intE a} {← intE b})"
  atom e "Bool"

/-- A proposition. -/
partial def propE (e : Expr) : M String := do
  let e := e.consumeMData
  if e.isConstOf ``True then return "true"
  if e.isConstOf ``False then return "false"
  if let .forallE _ d b _ := e then
    if !b.hasLooseBVars && (← isProp d) then
      return s!"(=> {← propE d} {← propE b})"
    return ← atom e "Bool"
  match e.getAppFnArgs with
  | (``And, #[a, b]) => return s!"(and {← propE a} {← propE b})"
  | (``Or, #[a, b]) => return s!"(or {← propE a} {← propE b})"
  | (``Not, #[a]) => return s!"(not {← propE a})"
  | (``Iff, #[a, b]) => return s!"(= {← propE a} {← propE b})"
  | (``Eq, #[t, a, b]) => eqE t a b
  | (``Ne, #[t, a, b]) => return s!"(not {← eqE t a b})"
  | (``LT.lt, #[t, _, a, b]) => ordE "<" t a b e
  | (``LE.le, #[t, _, a, b]) => ordE "<=" t a b e
  | (``GT.gt, #[t, _, a, b]) => ordE "<" t b a e
  | (``GE.ge, #[t, _, a, b]) => ordE "<=" t b a e
  | (``ite, #[_, c, _, a, b]) => return s!"(ite {← propE c} {← propE a} {← propE b})"
  -- only ever hypotheses, and `slotAxioms` says more of the slots the goal mentions
  | (``Ratsol.Layout.NestedSlotApart, #[_, _, _, _]) => return "true"
  | (``Ratsol.Layout.NestedSlotsDistinct, #[_, _, _, _, _, _]) => return "true"
  | _ => atom e "Bool"
end

/-- What `ms` satisfies under `MappingSlotsInjective n`, for the slots the goal mentions, and that the
    entries of a mapping inside a mapping collide with none of them. -/
def slotAxioms : M Unit := do
  let s ← get
  let some n := s.slotCount | return
  let w := s.entrySlots
  let ok (p k : String) := s!"(and (< {p} {n}) (< {k} {two160}))"
  -- the slots of `m` and those of `m'` have one in common
  let meet (m m' : String) := if w = 1 then s!"(= {m} {m'})" else
    s!"(and (< {m} (+ {m'} {w})) (< {m'} (+ {m} {w})))"
  for i in [0:s.slots.size] do
    let (p, k, m, nested) := s.slots[i]!
    if nested then assertSmt s!"(>= {m} {n})" else assertSmt s!"(=> {ok p k} (>= {m} {n}))"
    if w > 1 then assertSmt s!"(<= (+ {m} {w}) {two256})"
    for j in [i+1:s.slots.size] do
      let (p', k', m', nested') := s.slots[j]!
      let same := s!"(and (= {p} {p'}) (= {k} {k'}))"
      if nested || nested' then assertSmt s!"(=> {meet m m'} {same})"
      else assertSmt s!"(=> (and {ok p k} {ok p' k'} {meet m m'}) {same})"

/-- Each sum before the call is at least the sum of the entries of its mapping the goal reads, for
    distinct address keys. -/
def sumBounds : M Unit := do
  let s ← get
  for (p, c) in s.sums do
    let keyed := s.reads.toList.filterMap fun
      | (.entry q [k], w) => if q == p then some (k, w) else none
      | _ => none
    let mut terms : Array String := #[]
    for i in [0:keyed.length] do
      let (k, w) := keyed[i]!
      let conds := s!"(< {k} {two160})" :: (keyed.take i).map fun (k', _) => s!"(not (= {k} {k'}))"
      let cond := if conds.length == 1 then conds.head! else s!"(and {" ".intercalate conds})"
      terms := terms.push s!"(ite {cond} {w} 0)"
    match terms.toList with
    | [] => pure ()
    | [t] => assertSmt s!"(>= {c} {t})"
    | ts => assertSmt s!"(>= {c} (+ {" ".intercalate ts}))"

/-- Is `t` the type of a value a model can give: a number, a word or an address? -/
def isValueType (t : Expr) : MetaM Bool := do
  let t ← whnfR t
  return isConst t ``Nat || isConst t ``Int || isConst t ``EvmYul.UInt256 || t.isAppOf ``Fin

/-- A value of a type `isValueType` accepts. -/
def valueE (x : Expr) : M String := do
  let t ← whnfR (← inferType x)
  if isConst t ``Int then intE x
  else if isConst t ``EvmYul.UInt256 then wordE x
  else if t.isAppOf ``Fin then finE x
  else natE x

/-- The constant of a witness: a variable bound by a `forall` in the conclusion. -/
def witnessConst (x : Expr) : M Unit := do
  let c ← valueE x
  modify fun s => { s with witnesses := s.witnesses.push c }

/-- How the word of a returned value `res` is written in a statement. -/
inductive WordForm where
  /-- `K * res`, for a `bytesN`; `res` itself, with `K = 1`, for most types. -/
  | scaled (k : Nat)
  /-- `signExtend bits res`, for an `intN`. -/
  | signed (bits : Nat)

/-- The parts of a conjunction, in order, however it is bracketed. -/
partial def conjuncts (e : Expr) : List Expr :=
  match e.consumeMData.getAppFnArgs with
  | (``And, #[a, b]) => conjuncts a ++ conjuncts b
  | _ => [e]

/-- The parts `B`, `w`, `v` and `Q x` of the returned word of a statement,
    `∃ res, res < B ∧ v.toByteArray = (UInt256.ofNat (w res)).toByteArray ∧ Q res`, for the
    variable `x`; `Q x` is `True` for a function with no `ensures`, where `∧ Q res` is gone. The equation may
    be any part of a conjunction: where the value of a later result is known, the simplifier puts that
    result's equation next to this one. -/
def returnedWord? (body : Expr) (x : Expr) : MetaM (Option (Expr × WordForm × Expr × Expr)) := do
  let body := body.instantiate1 x
  let isX (e : Expr) : Bool := e.consumeMData == x
  -- the `w` of `(UInt256.ofNat (w x)).toByteArray`
  let formOfX? (e : Expr) : MetaM (Option WordForm) := do
    match e.consumeMData.getAppFnArgs with
    | (``EvmYul.UInt256.toByteArray, #[w]) =>
      match w.consumeMData.getAppFnArgs with
      | (``EvmYul.UInt256.ofNat, #[y]) =>
        if isX y then return some (.scaled 1)
        match y.consumeMData.getAppFnArgs with
        | (``HMul.hMul, #[_, _, _, _, k, y]) =>
          if !isX y then return none
          match ← natLit? k with
          | none | some 0 => return none
          | some k => return some (.scaled k)
        | (``Ratsol.Abi.signExtend, #[bits, y]) =>
          if isX y then return (← natLit? bits).map .signed else return none
        | _ => return none
      | _ => return none
    | _ => return none
  let (``And, #[lt, rest]) := body.consumeMData.getAppFnArgs | return none
  let (``LT.lt, #[_, _, y, bound]) := lt.consumeMData.getAppFnArgs | return none
  if !isX y || bound.containsFVar x.fvarId! then return none
  let parts := conjuncts rest
  for (part, i) in parts.zipIdx do
    let (``Eq, #[_, lhs, rhs]) := part.consumeMData.getAppFnArgs | continue
    let (``EvmYul.UInt256.toByteArray, #[v]) := lhs.consumeMData.getAppFnArgs | continue
    if v.containsFVar x.fvarId! then continue
    if let some w ← formOfX? rhs then
      let q := match (parts.eraseIdx i).reverse with
        | [] => mkConst ``True
        | last :: others => others.foldl (fun acc e => mkAnd e acc) last
      return some (bound, w, v, q)
  return none

/-- The conclusion of the goal, or a part of it, positive if `pos`. Every counterexample must stay
    a model of the negation of the result, so the result may be stronger than the conclusion where
    it is positive, and weaker where it is negative: a `forall` in a positive place (or an `∃` in a
    negative one) becomes its body for a witness, a constant the solver chooses; the `∃` of a
    returned word in a positive place becomes its body for that word, which implies it; any other
    quantifier is unknown. -/
partial def conclusionE (e : Expr) (pos : Bool) : M String := do
  let e := e.consumeMData
  match e with
  | .forallE n d b bi =>
    if !b.hasLooseBVars && (← isProp d) then
      return s!"(=> {← conclusionE d (!pos)} {← conclusionE b pos})"
    if pos && (← isValueType d) then
      withLocalDecl n bi d fun x => do
        witnessConst x
        conclusionE (b.instantiate1 x) pos
    else atom e "Bool"
  | _ =>
    match e.getAppFnArgs with
    | (``And, #[a, b]) => return s!"(and {← conclusionE a pos} {← conclusionE b pos})"
    | (``Or, #[a, b]) => return s!"(or {← conclusionE a pos} {← conclusionE b pos})"
    | (``Not, #[a]) => return s!"(not {← conclusionE a (!pos)})"
    | (``Exists, #[t, .lam n _ body bi]) =>
      if !pos && (← isValueType t) then
        withLocalDecl n bi t fun x => do
          witnessConst x
          conclusionE (body.instantiate1 x) pos
      else if pos then
        withLocalDecl n bi t fun x => do
          match ← returnedWord? body x with
          | some (bound, form, v, q) =>
            let word := mkApp (mkConst ``EvmYul.UInt256.toNat) v
            let r ← match form with
              | .scaled 1 => pure word
              | .scaled k => mkAppM ``HDiv.hDiv #[word, mkNatLit k]
              | .signed bits => mkAppM ``HMod.hMod #[word, mkNatLit (2 ^ bits)]
            let q := (q.abstract #[x]).instantiate1 r
            let bound := (bound.abstract #[x]).instantiate1 r
            let fits := s!"(< {← natE r} {← natE bound})"
            let fits ← match form with
              | .scaled 1 => pure fits
              | .scaled k => pure s!"(= (mod {← natE word} {k}) 0) {fits}"
              | .signed bits =>
                pure s!"(= {← natE (mkApp2 (mkConst ``Ratsol.Abi.signExtend) (mkNatLit bits) r)} \
                  {← natE word}) {fits}"
            return s!"(and {fits} {← conclusionE q pos})"
          | none => atom e "Bool"
      else atom e "Bool"
    | _ => propE e

/-- The SMT query for the open goal `g` of a function whose call's values have the names in
    `roles`. -/
def query (g : MVarId) (roles : Roles) : MetaM Query := g.withContext do
  let run : M (Option String × Option String × Option String × List (Option String) ×
      List (Option String) × Option String × Option String) := do
    -- the call's values first, so that every one of them has a constant and its bounds
    let lctx ← getLCtx
    let role (n : Name) : M (Option String) := do
      let some d := lctx.findFromUserName? n | return none
      if !(← isValueType d.type) then return none
      some <$> valueE d.toExpr
    if let some d := lctx.findFromUserName? roles.storage then
      modify fun s => { s with storage := some d.fvarId }
    if let some d := lctx.findFromUserName? roles.immutables then
      modify fun s => { s with immutables := some d.fvarId }
    let self ← role roles.self
    let caller ← role roles.caller
    let value ← role roles.value
    let args ← roles.args.mapM role
    let ghosts ← roles.ghosts.mapM role
    let size ← role roles.calldataSize
    let selector ← role roles.selector
    for d in lctx do
      if d.isImplementationDetail then continue
      if ← isProp d.type then
        let t ← instantiateMVars d.type
        -- the collision freedom of keccak256, a hypothesis of the theorem: what it says of the
        -- slots the goal mentions is asserted at the end (`slotAxioms`)
        if let (``Ratsol.Layout.MappingSlotsInjective, #[n]) := t.consumeMData.getAppFnArgs then
          if let some n ← natLit? n then
            modify fun s => { s with slotCount := some n }
            continue
        if let (``Ratsol.Layout.MemberSlotsInjective, #[_, w]) := t.consumeMData.getAppFnArgs then
          if let some w ← natLit? w then
            modify fun s => { s with entrySlots := w }
            continue
        assertSmt (← propE t)
    assertSmt s!"(not {← conclusionE (← instantiateMVars (← g.getType)) true})"
    slotAxioms
    sumBounds
    return (self, caller, value, args, ghosts, size, selector)
  let ((self, caller, value, args, ghosts, size, selector), s) ← (run.run roles).run {}
  let named := ([self, caller, value, size, selector] ++ args ++ ghosts).filterMap id ++
    s.immutableReads.toList.map (·.2) ++ s.sums.toList.map (·.2) ++
    (s.reads.toList.flatMap fun (p, w) => match p with
      | .slot _ => [w]
      | .entry _ keys => keys ++ [w]
      | .member _ key _ => [key, w]) ++ s.witnesses.toList
  let named := named.eraseDups
  let header := #["(set-logic ALL)", "(set-option :produce-models true)"] ++
    (if s.usesSw then #["(declare-fun sw (Int) Int)"] else #[]) ++
    (if s.usesMs then #["(declare-fun ms (Int Int) Int)"] else #[])
  let names := String.intercalate " " named
  let footer := #["(check-sat)"] ++ (if named.isEmpty then #[] else #[s!"(get-value ({names}))"])
  let lines := header ++ s.decls ++ s.asserts.toList.toArray ++ footer
  let script := "\n".intercalate lines.toList ++ "\n"
  return Query.mk script caller value args s.reads.toList s.witnesses.toList ghosts s.sums.toList
    size selector self s.immutableReads.toList

def Place.toJson : Place × String → Json
  | (.slot n, w) => .mkObj [("slot", n), ("word", w)]
  | (.entry p keys, w) =>
    .mkObj [("mapping", p), ("keys", .arr (keys.map Json.str).toArray), ("word", w)]
  | (.member p key i, w) =>
    .mkObj [("mapping", p), ("keys", .arr #[Json.str key]), ("member", i), ("word", w)]

def Query.toJson (q : Query) : Json :=
  let opt : Option String → Json := fun | some c => .str c | none => .null
  -- the calldata only for a call to `fallback`
  let calldata := [("calldataSize", q.calldataSize), ("selector", q.selector)].filterMap
    fun (k, c) => c.map fun c => (k, Json.str c)
  -- only for a contract whose address or immutables matter
  let deployed : List (String × Json) := (q.self.map fun c => ("self", Json.str c)).toList ++
    if q.immutables.isEmpty then [] else
      [("immutables", .arr (q.immutables.map fun (n, c) =>
        Json.mkObj [("name", n), ("word", c)]).toArray)]
  let call : List (String × Json) := [("script", q.script), ("caller", opt q.caller), ("value", opt q.value),
    ("args", .arr (q.args.map opt).toArray),
    ("storage", .arr (q.storage.map Place.toJson).toArray),
    ("witnesses", .arr (q.witnesses.map Json.str).toArray),
    ("ghosts", .arr (q.ghosts.map opt).toArray),
    ("sums", .arr (q.sums.map fun (p, c) => Json.mkObj [("mapping", p), ("sum", c)]).toArray)]
  .mkObj (calldata ++ call ++ deployed)

def Place.fromJson? (j : Json) : Except String (Place × String) := do
  let word ← j.getObjValAs? String "word"
  match j.getObjValAs? Nat "slot" with
  | .ok n => return (.slot n, word)
  | .error _ =>
    let keys ← (← j.getObjVal? "keys" >>= (·.getArr?)).toList.mapM (·.getStr?)
    if keys.isEmpty then throw "a mapping entry with no key"
    let p ← j.getObjValAs? Nat "mapping"
    match keys, j.getObjValAs? Nat "member" with
    | [key], .ok i => return (.member p key i, word)
    | _, _ => return (.entry p keys, word)

/-- The query `Query.toJson` wrote. -/
def Query.fromJson? (j : Json) : Except String Query := do
  let opt : Json → Except String (Option String)
    | .null => pure none
    | c => some <$> c.getStr?
  let arr (k : String) : Except String (List Json) :=
    return (← j.getObjVal? k >>= (·.getArr?)).toList
  let script ← j.getObjValAs? String "script"
  let caller ← opt (← j.getObjVal? "caller")
  let value ← opt (← j.getObjVal? "value")
  let args ← (← arr "args").mapM opt
  let storage ← (← arr "storage").mapM Place.fromJson?
  let witnesses ← (← arr "witnesses").mapM (·.getStr?)
  let ghosts ← ((arr "ghosts").toOption.getD []).mapM opt
  let sums ← ((arr "sums").toOption.getD []).mapM fun s => do
    return ((← s.getObjValAs? Nat "mapping"), (← s.getObjValAs? String "sum"))
  let calldataSize ← opt ((j.getObjVal? "calldataSize").toOption.getD .null)
  let selector ← opt ((j.getObjVal? "selector").toOption.getD .null)
  let immutables ← ((arr "immutables").toOption.getD []).mapM fun s => do
    return ((← s.getObjValAs? Nat "name"), (← s.getObjValAs? String "word"))
  let self := (j.getObjValAs? String "self").toOption
  return Query.mk script caller value args storage witnesses ghosts sums calldataSize selector self
    immutables

/-- Logs the SMT query for the main goal, whose call's values are named `caller`, `value`, for the
    ghost variables the names in brackets, if any, and for the arguments the other names; the goal
    is left as it is. -/
syntax "smt_query" (" [" (ppSpace ident)* "]")? (ppSpace ident)* : tactic

elab_rules : tactic
  | `(tactic| smt_query $[[$ghosts*]]? $args*) => do
    let ghosts := (ghosts.getD #[]).toList.map (·.getId)
    let q ← query (← Elab.Tactic.getMainGoal) { args := args.toList.map (·.getId), ghosts }
    logInfo q.script

end Ratsol.VC.Smt
