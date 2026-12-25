import Ratsol.Yul.MulDiv

/-!
# `Math.mulDiv` by a constant, as `solc` compiles it

When every caller of `Math.mulDiv` divides by the same constant, as in a fee of `rate / 10000`,
`solc` specializes `fun_mulDiv` for it. The divisor `d = 2 ^ k * o`, with `o` odd, is known, so the
shifts by `k` and the inverse of `o` modulo `2 ^ 256` are constants in the code, and nothing checks
for a zero divisor. There are three forms (`Divisor`):

* `even`: `mul(or(shr(k, …), shl(256 - k, …)), i)`, with the inverse `i`;
* `power`: the same without the product, for `d = 2 ^ k`, which also divides a product that fits in
  one word by a shift;
* `odd`: `mul(sub(…), i)`, without the shifts.

`call_mulDivConstant` proves what a call does: it reverts with `Panic(0x11)` if `⌊x * y / d⌋` does
not fit in 256 bits, and otherwise returns `⌊x * y / d⌋` and changes nothing. As for `mulDivDef`, the
theorem is about a definition, `mulDivConstantDef`, which the kernel compares with the contract's.
That the constants in it belong together (`Divisor.valid`) is a computation, which the kernel does too.

A constant 1 or `2 ^ 256 - 1`, as the divisor or a factor, gives another body, which is not covered.

`HasMulDiv` puts these forms and those of `Ratsol.Yul.MulDiv` together, for symbolic execution.
-/

namespace Ratsol.Yul.MulDiv

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Abi Ratsol.Math Ratsol

/-! ## The code -/

/-- A constant divisor `d`, with the constants `solc` computes from it. -/
inductive Divisor where
  /-- `2 ^ k * o` with `o` odd, and the inverse `i` of `o` modulo `2 ^ 256`. -/
  | even (d : Constant) (k : Nat) (i : Constant)
  /-- `2 ^ k`. -/
  | power (d : Constant) (k : Nat)
  /-- An odd number, and its inverse `i` modulo `2 ^ 256`. -/
  | odd (d : Constant) (i : Constant)
  deriving BEq, Repr, Lean.ToExpr

def Divisor.constant : Divisor → Constant
  | .even d _ _ => d
  | .power d _ => d
  | .odd d _ => d

/-- The divisor as a number. -/
def Divisor.value (d : Divisor) : Nat := d.constant.word.toNat

/-- Whether the constants are what `Divisor` says they are. -/
def Divisor.valid : Divisor → Bool
  | .even d k i => 0 < k && k < 256 && d.word.toNat % 2 ^ k == 0 && d.word.toNat / 2 ^ k % 2 == 1
      && d.word.toNat / 2 ^ k * i.word.toNat % 2 ^ 256 == 1
  | .power d k => 0 < k && k < 256 && d.word.toNat == 2 ^ k
  | .odd d i => d.word.toNat % 2 == 1 && d.word.toNat * i.word.toNat % 2 ^ 256 == 1

/-- The quotient of a product that fits in one word. -/
def Divisor.narrow : Divisor → Expr
  | .power _ k => .Call (.inl .SHR) [.Lit (.ofNat k), .Var "var_low"]
  | d => .Call (.inl .DIV) [.Var "var_low", d.constant.expr]

/-- `var_high`, or its definition where it is used only once. -/
def Divisor.high : Divisor → Expr
  | .odd _ _ => <<sub(_2, _1)>>
  | _ => .Var "var_high"

/-- `mulmod(x, y, d)`. -/
def remainder (fs : Factors) (d : Constant) : Expr :=
  .Call (.inl .MULMOD) [fs.x, fs.y, d.expr]

/-- The product minus the remainder, divided by `2 ^ k`, from its two words. -/
def shifts (k : Nat) : Expr :=
  .Call (.inl .OR) [.Call (.inl .SHR) [.Lit (.ofNat k), <<sub(var_low, var_remainder)>>],
    .Call (.inl .SHL) [.Lit (.ofNat (256 - k)), <<sub(var_high, gt(var_remainder, var_low))>>]]

/-- The 512-bit division. -/
def Divisor.wide (fs : Factors) : Divisor → List Stmt
  | .even d k i => [
      .Let ["var_remainder"] (some (remainder fs d)),
      .Let ["var_result"] (some (.Call (.inl .MUL) [shifts k, i.expr]))]
  | .power d k => [
      .Let ["var_remainder"] (some (remainder fs d)),
      .Let ["var_result"] (some (shifts k))]
  | .odd d i => [
      .Let ["var_result"] (some (.Call (.inl .MUL)
        [.Call (.inl .SUB) [.Var "var_low", remainder fs d], i.expr]))]

/-- The 512-bit product, with `var_high` where the division uses it. -/
def Divisor.product (fs : Factors) (shift : Option Nat) : Divisor → List Stmt
  | .odd _ _ => residues fs shift
  | _ => MulDiv.product fs shift

/-- The body after the product: the division of a product that fits in one word, the check that the
quotient fits, and the 512-bit division. -/
def divideConstant (fs : Factors) (d : Divisor) : List Stmt :=
  .If <<eq(_2, _1)>> [<s var_result_1 := 0>, .Let ["var_result"] (some d.narrow), <s leave>] ::
  .If (.Call (.inl .ISZERO) [.Call (.inl .GT) [d.constant.expr, d.high]]) [
    <s mstore(var_result_1, 0x4e487b71)>,
    <s mstore(0x20, 0x11)>,
    <s revert(0x1c, 0x24)>] ::
  d.wide fs

/-- `fun_mulDiv` specialized for the divisor `d`. -/
def mulDivConstantDef (fs : Factors) (shift : Option Nat) (d : Divisor) : FunctionDefinition :=
  .Def fs.names ["var_result"]
    (<s let var_result_1 := 0> :: d.product fs shift ++ divideConstant fs d)

/-! ## The result as a word expression -/

/-- The quotient of a product that fits in one word. -/
def Divisor.narrowWord (x y : UInt256) : Divisor → UInt256
  | .power _ k => (x.mul y).shiftRight (.ofNat k)
  | d => (x.mul y).div d.constant.word

/-- `or(shr(k, …), shl(256 - k, …))`. -/
def shiftsWord (x y d : UInt256) (k : Nat) : UInt256 :=
  (((x.mul y).sub (x.mulMod y d)).shiftRight (.ofNat k)).lor
    (((highWord x y).sub ((x.mulMod y d).gt (x.mul y))).shiftLeft (.ofNat (256 - k)))

/-- `var_result` at the end of the body. -/
def Divisor.wideWord (x y : UInt256) : Divisor → UInt256
  | .even d k i => (shiftsWord x y d.word k).mul i.word
  | .power d k => shiftsWord x y d.word k
  | .odd d i => ((x.mul y).sub (x.mulMod y d.word)).mul i.word

/-! ## Its value -/

theorem ofNat_toNat (a : UInt256) : UInt256.ofNat a.toNat = a := by
  obtain ⟨v, hv, rfl⟩ := UInt256.exists_ofNat a
  rw [UInt256.toNat_ofNat, Nat.mod_eq_of_lt hv]

theorem toNat_lt (a : UInt256) : a.toNat < 2 ^ 256 := by
  obtain ⟨v, hv, rfl⟩ := UInt256.exists_ofNat a
  rw [UInt256.toNat_ofNat]; exact Nat.mod_lt _ (by decide)

/-- `2 ^ k * o` with `o` odd, as `shiftsWord_ofNat` has it. -/
private theorem split_even {d k : Nat} (h0 : d % 2 ^ k = 0) (h1 : d / 2 ^ k % 2 = 1) :
    d = 2 ^ k * (2 * (d / 2 ^ k / 2) + 1) := by
  have h := Nat.div_add_mod d (2 ^ k)
  have h2 : 2 * (d / 2 ^ k / 2) + 1 = d / 2 ^ k := by omega
  rw [h2]; omega

theorem Divisor.value_pos {d : Divisor} (h : d.valid = true) : 0 < d.value := by
  cases d with
  | even d k i =>
    simp only [Divisor.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    refine Nat.pos_of_ne_zero fun h0 => ?_
    simp only [Divisor.value, Divisor.constant] at h0
    simp [h0] at h
  | power d k =>
    simp only [Divisor.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simp only [Divisor.value, Divisor.constant, h.2]
    exact Nat.two_pow_pos k
  | odd d i =>
    simp only [Divisor.valid, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Divisor.value, Divisor.constant]
    omega

section Value

variable {x y : Nat} {d : Divisor}

theorem Divisor.narrowWord_ofNat (h : d.valid = true) (hp : x * y < 2 ^ 256) :
    d.narrowWord (.ofNat x) (.ofNat y) = .ofNat (x * y / d.value) := by
  have hdiv (c : Constant) : ((UInt256.ofNat x).mul (.ofNat y)).div c.word
      = .ofNat (x * y / c.word.toNat) := by
    conv => lhs; rw [← ofNat_toNat c.word]
    rw [UInt256.mul_ofNat, UInt256.div_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt hp,
      Nat.mod_eq_of_lt (toNat_lt _)]
  cases d with
  | even d k i => exact hdiv d
  | odd d i => exact hdiv d
  | power d k =>
    simp only [Divisor.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simp only [Divisor.narrowWord, Divisor.value, Divisor.constant, h.2]
    rw [UInt256.mul_ofNat, UInt256.shiftRight_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt hp,
      Nat.mod_eq_of_lt (Nat.lt_trans h.1.2 (by decide)), ite_eq_right (by omega),
      Nat.shiftRight_eq_div_pow]

theorem Divisor.wideWord_ofNat (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (h : d.valid = true)
    (hfit : x * y / 2 ^ 256 < d.value) :
    d.wideWord (.ofNat x) (.ofNat y) = .ofNat (x * y / d.value) := by
  have hq := (div_lt_iff (p := x * y) (Nat.zero_lt_of_lt hfit)).2 hfit
  cases d with
  | even d k i =>
    simp only [Divisor.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hk0, hk⟩, h0⟩, h1⟩, hi⟩ := h
    simp only [Divisor.value, Divisor.constant] at hfit hq ⊢
    simp only [Divisor.wideWord, shiftsWord]
    have hlt := toNat_lt d.word
    have hs := split_even h0 h1
    have ho : 2 * (d.word.toNat / 2 ^ k / 2) + 1 = d.word.toNat / 2 ^ k := by omega
    rw [← ofNat_toNat i.word]
    conv => lhs; rw [← ofNat_toNat d.word]
    generalize d.word.toNat = d at *
    generalize d / 2 ^ k / 2 = m at *
    rw [← ho] at hi
    subst hs
    rw [shiftsWord_ofNat hx hy hk0 hk hlt hfit, UInt256.mul_ofNat, exact_div hq hi]
  | power d k =>
    simp only [Divisor.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hk0, hk⟩, hd⟩ := h
    simp only [Divisor.value, Divisor.constant] at hfit hq ⊢
    simp only [Divisor.wideWord, shiftsWord]
    have hlt := toNat_lt d.word
    conv => lhs; rw [← ofNat_toNat d.word]
    rw [hd] at hlt hfit hq ⊢
    have h := shiftsWord_ofNat (m := 0) hx hy hk0 hk
    simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] at h
    rw [h hlt hfit, Nat.mod_eq_of_lt hq]
  | odd d i =>
    simp only [Divisor.valid, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Divisor.value, Divisor.constant] at hfit hq ⊢
    simp only [Divisor.wideWord]
    have hlt := toNat_lt d.word
    rw [← ofNat_toNat i.word]
    conv => lhs; rw [← ofNat_toNat d.word]
    rw [exactWord_ofNat hx hy (by omega) hlt, UInt256.mul_ofNat, exact_div hq h.2]

end Value

/-! ## Calls -/

section Call

variable {shared : SharedState .Yul} {store : VarStore} {co : Option YulContract}
  {acc : Account .Yul} {f : String} {fs : Factors} {shift : Option Nat} {d : Divisor}
  {args : List UInt256}

/-- The three ways through the body, as words. -/
theorem call_constant_words (fuel : Nat) {x y : UInt256}
    (hacc : shared.accountMap.find? shared.executionEnv.codeOwner = some acc)
    (hf : (co.getD acc.code).functions.lookup f = some (mulDivConstantDef fs shift d))
    (ho : Operands fs shift (argStore fs.names args) x y) :
    ((differenceWord x y).eq (borrowWord x y) = .ofNat 1 →
      call (fuel + 50) args (some f) co (.Ok shared store)
        = .ok (.Ok shared store, [d.narrowWord x y])) ∧
    ((differenceWord x y).eq (borrowWord x y) = .ofNat 0 →
      d.constant.word.gt (highWord x y) = .ofNat 1 →
      call (fuel + 50) args (some f) co (.Ok shared store)
        = .ok (.Ok shared store, [d.wideWord x y])) ∧
    ((differenceWord x y).eq (borrowWord x y) = .ofNat 0 →
      d.constant.word.gt (highWord x y) = .ofNat 0 →
      call (fuel + 50) args (some f) co (.Ok shared store)
        = .error (.Revert (panicData panicOverflow))) := by
  obtain ⟨hx, hy, hlow⟩ := ho
  have hc (c : Constant) := reads_constant (argStore fs.names args) c
  simp only [highWord, differenceWord, borrowWord, residueWord, Nat.reducePow, Nat.reduceSub]
  refine ⟨fun hhigh => ?_, fun hhigh hfit => ?_, fun hhigh hfit => ?_⟩ <;> rw [call] <;>
    simp only [Yul.State.sharedState, Yul.State.executionEnv, hacc, hf, mulDivConstantDef,
      FunctionDefinition.params, FunctionDefinition.body, FunctionDefinition.rets, initcall_ok] <;>
    generalize argStore fs.names args = start at * <;>
    simp only [Reads] at hx hy hc <;>
    cases d <;>
    simp only [Divisor.constant, Divisor.product, MulDiv.product, residues, divideConstant,
      Divisor.narrow, Divisor.high, Divisor.wide, remainder, shifts, List.cons_append,
      List.nil_append] at * <;>
    run_body [hx, hy, hlow, hc, hhigh, *]
  all_goals first | rfl | exact panicLibrary_H_return _ panicOverflow

/-- What a call of `fun_mulDiv` specialized for the divisor `d` does, with fuel at least 50, for the
factors `x` and `y`: it reverts with `Panic(0x11)` if `⌊x * y / d⌋` does not fit in 256 bits, and
otherwise returns `⌊x * y / d⌋` and leaves the state as it was. -/
theorem call_mulDivConstant (fuel : Nat) {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256)
    (hacc : shared.accountMap.find? shared.executionEnv.codeOwner = some acc)
    (hf : (co.getD acc.code).functions.lookup f = some (mulDivConstantDef fs shift d))
    (ho : Operands fs shift (argStore fs.names args) (.ofNat x) (.ofNat y))
    (hv : d.valid = true) :
    call (fuel + 50) args (some f) co (.Ok shared store)
      = if x * y / d.value < 2 ^ 256 then .ok (.Ok shared store, [.ofNat (x * y / d.value)])
        else .error (.Revert (panicData panicOverflow)) := by
  obtain ⟨hnarrow, hwide, hlarge⟩ := call_constant_words (store := store) fuel hacc hf ho
  obtain ⟨hhigh, heq⟩ := highWord_ofNat hx hy
  have hpos := Divisor.value_pos hv
  have hlt : x * y / 2 ^ 256 < 2 ^ 256 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact Nat.mul_lt_mul'' hx hy
  have hgt : d.constant.word.gt (highWord (.ofNat x) (.ofNat y))
      = if x * y / 2 ^ 256 < d.value then .ofNat 1 else .ofNat 0 := by
    conv => lhs; rw [← ofNat_toNat d.constant.word]
    rw [hhigh, UInt256.gt_ofNat, Nat.mod_eq_of_lt (toNat_lt _), Nat.mod_eq_of_lt hlt]
    rfl
  by_cases hh : x * y / 2 ^ 256 = 0
  · rw [ite_eq_left hh] at heq
    have hp : x * y < 2 ^ 256 := by omega
    rw [hnarrow heq, Divisor.narrowWord_ofNat hv hp,
      ite_eq_left (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hp)]
  · rw [ite_eq_right hh] at heq
    by_cases hfit : x * y / 2 ^ 256 < d.value
    · rw [ite_eq_left hfit] at hgt
      rw [hwide heq hgt, Divisor.wideWord_ofNat hx hy hv hfit,
        ite_eq_left ((div_lt_iff hpos).2 hfit)]
    · rw [ite_eq_right hfit] at hgt
      rw [hlarge heq hgt, ite_eq_right (fun h => hfit ((div_lt_iff hpos).1 h))]

end Call

/-! ## `mulDiv` in a contract, in any of the forms -/

/-- The value of `x`, if it is a constant. -/
def Factors.constantX? : Factors → Option Nat
  | .constantX c => some c.word.toNat
  | _ => none

/-- The value of `y`, if it is a constant. -/
def Factors.constantY? : Factors → Option Nat
  | .constantY c => some c.word.toNat
  | _ => none

/-- Whether `lowProduct fs shift` is the low word of the product: a shift must be by the exponent of
the constant factor. -/
def Factors.validShift (fs : Factors) : Option Nat → Bool
  | none => true
  | some k => k < 256 && (fs.constantX?.or fs.constantY? == some (2 ^ k))

/-- The contract `c` has OpenZeppelin's `mulDiv` as its function `f`. The operands `x`, `y` and `d`
are arguments of the function (`none`), or the constant it is specialized for (`some v`). -/
inductive HasMulDiv : (x y d : Option Nat) → YulContract → YulFunctionName → Prop where
  | inline {c : YulContract} {f : YulFunctionName} (fs : Factors) (shift : Option Nat)
    (h : c.functions.lookup f = some (mulDivDef fs shift divideInline))
    (hs : fs.validShift shift = true) : HasMulDiv fs.constantX? fs.constantY? none c f
  | byCall {c : YulContract} {f : YulFunctionName} (fs : Factors) (shift : Option Nat)
    (helper : YulFunctionName)
    (h : c.functions.lookup f = some (mulDivDef fs shift (divideByCall helper)))
    (hw : c.functions.lookup helper = some wrappingDivDef)
    (hs : fs.validShift shift = true) : HasMulDiv fs.constantX? fs.constantY? none c f
  | constant {c : YulContract} {f : YulFunctionName} (fs : Factors) (shift : Option Nat)
    (d : Divisor) (h : c.functions.lookup f = some (mulDivConstantDef fs shift d))
    (hs : fs.validShift shift = true) (hd : d.valid = true) :
    HasMulDiv fs.constantX? fs.constantY? (some d.value) c f

/-- The words `args` are the arguments for the operands `ops`, each a constant or not, with its
value. -/
inductive Arguments : (ops : List (Option Nat × Nat)) → (args : List UInt256) → Prop where
  | nil : Arguments [] []
  | argument {ops args} (w : UInt256) {v : Nat} (h : w.toNat = v) (hs : Arguments ops args) :
    Arguments ((none, v) :: ops) (w :: args)
  | constant {ops args} (v : Nat) (hs : Arguments ops args) : Arguments ((some v, v) :: ops) args

/-- The low word, when the constant factor is `2 ^ k`. -/
private theorem shiftLeft_eq_mul {k : Nat} (hk : k < 256) (v : UInt256) :
    v.shiftLeft (.ofNat k) = v.mul (.ofNat (2 ^ k)) := by
  obtain ⟨v, hv, rfl⟩ := UInt256.exists_ofNat v
  rw [UInt256.shiftLeft_ofNat, UInt256.mul_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide)),
    ite_eq_right (by omega), Nat.mod_eq_of_lt hv, Nat.shiftLeft_eq]

private theorem mul_comm (a b : UInt256) : a.mul b = b.mul a := by
  obtain ⟨a, _, rfl⟩ := UInt256.exists_ofNat a
  obtain ⟨b, _, rfl⟩ := UInt256.exists_ofNat b
  rw [UInt256.mul_ofNat, UInt256.mul_ofNat, Nat.mul_comm]

/-- The operands of a call whose arguments are `args`: `rest` are the parameters after the factors. -/
theorem operands_of_arguments {fs : Factors} {shift : Option Nat} (hs : fs.validShift shift = true)
    {a b : Nat} (rest : List Identifier) {ops : List (Option Nat × Nat)} {args : List UInt256}
    (h : Arguments ((fs.constantX?, a) :: (fs.constantY?, b) :: ops) args) :
    a < 2 ^ 256 ∧ b < 2 ^ 256 ∧
      Operands fs shift (argStore (fs.names ++ rest) args) (.ofNat a) (.ofNat b) := by
  have read {names : List Identifier} {ws : List UInt256} {name : Identifier} {w : UInt256}
      (hn : name ∈ ["var_x", "var_y", "var_denominator"])
      (hl : (argStore names ws).lookup name = some w) :
      Reads (argStore names ws) (.Var name) (.ofNat w.toNat) := by
    rw [ofNat_toNat]; exact reads_parameter hn hl
  cases fs with
  | params =>
    cases h with | argument x hx h => cases h with | argument y hy h =>
    subst hx hy
    refine ⟨toNat_lt x, toNat_lt y, ?_⟩
    cases shift with
    | some k => simp [Factors.validShift, Factors.constantX?, Factors.constantY?] at hs
    | none =>
      refine .mul (read (by decide) ?_) (read (by decide) ?_)
      · simp [Factors.names, argStore]
      · simp only [Factors.names, argStore, List.cons_append, List.nil_append, List.zip_cons_cons,
          List.foldr_cons]
        rw [Finmap.lookup_insert_of_ne _ (by decide), Finmap.lookup_insert]
  | constantX c =>
    cases h with | constant _ h => cases h with | @argument _ ws y _ hy h =>
    subst hy
    have hc := reads_constant (argStore ((Factors.constantX c).names ++ rest) (y :: ws)) c
    have hy := read (names := (Factors.constantX c).names ++ rest) (ws := y :: ws) (name := "var_y")
      (w := y) (by decide) (by simp [Factors.names, argStore])
    refine ⟨toNat_lt _, toNat_lt y, ?_⟩
    rw [ofNat_toNat]
    cases shift with
    | none => exact .mul hc hy
    | some k =>
      simp only [Factors.validShift, Factors.constantX?, Factors.constantY?, Option.or,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.some.injEq] at hs
      refine .shl hc hy hy ?_
      rw [shiftLeft_eq_mul hs.1, ← hs.2, ofNat_toNat c.word, mul_comm]
  | constantY c =>
    cases h with | @argument _ ws x _ hx h => cases h with | constant _ h =>
    subst hx
    have hc := reads_constant (argStore ((Factors.constantY c).names ++ rest) (x :: ws)) c
    have hx := read (names := (Factors.constantY c).names ++ rest) (ws := x :: ws) (name := "var_x")
      (w := x) (by decide) (by simp [Factors.names, argStore])
    refine ⟨toNat_lt x, toNat_lt _, ?_⟩
    rw [ofNat_toNat c.word]
    cases shift with
    | none => exact .mul hx hc
    | some k =>
      simp only [Factors.validShift, Factors.constantX?, Factors.constantY?, Option.or,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.some.injEq] at hs
      refine .shl hx hc hx ?_
      rw [shiftLeft_eq_mul hs.1, ← hs.2, ofNat_toNat c.word]

/-- The divisor of a call, when it is an argument. -/
theorem divisor_of_arguments {fs : Factors} {a b e : Nat} {args : List UInt256}
    (h : Arguments [(fs.constantX?, a), (fs.constantY?, b), (none, e)] args) :
    e < 2 ^ 256 ∧
      Reads (argStore (fs.names ++ ["var_denominator"]) args) (.Var "var_denominator") (.ofNat e) := by
  have last {names : List Identifier} {ws : List UInt256} {w : UInt256}
      (hl : (argStore names ws).lookup "var_denominator" = some w) :
      w.toNat < 2 ^ 256 ∧ Reads (argStore names ws) (.Var "var_denominator") (.ofNat w.toNat) := by
    rw [ofNat_toNat]; exact ⟨toNat_lt w, reads_parameter (by decide) hl⟩
  cases fs with
  | params =>
    cases h with | argument x hx h => cases h with | argument y hy h => cases h with | argument d hd h =>
    cases h; subst hd
    refine last ?_
    simp only [Factors.names, argStore, List.cons_append, List.nil_append, List.zip_cons_cons,
      List.foldr_cons]
    rw [Finmap.lookup_insert_of_ne _ (by decide), Finmap.lookup_insert_of_ne _ (by decide),
      Finmap.lookup_insert]
  | constantX c =>
    cases h with | constant _ h => cases h with | argument y hy h => cases h with | argument d hd h =>
    cases h; subst hd
    refine last ?_
    simp only [Factors.names, argStore, List.cons_append, List.nil_append, List.zip_cons_cons,
      List.foldr_cons]
    rw [Finmap.lookup_insert_of_ne _ (by decide), Finmap.lookup_insert]
  | constantY c =>
    cases h with | argument x hx h => cases h with | constant _ h => cases h with | argument d hd h =>
    cases h; subst hd
    refine last ?_
    simp only [Factors.names, argStore, List.cons_append, List.nil_append, List.zip_cons_cons,
      List.foldr_cons]
    rw [Finmap.lookup_insert_of_ne _ (by decide), Finmap.lookup_insert]

/-- What a call of a `mulDiv` with the operands `a`, `b` and `e` does, in the contract `c` that `hcode`
says the call runs in: the form in which symbolic execution rewrites a call, with `2 ^ 256` as the
literal that `simp` writes. -/
theorem HasMulDiv.call_eq {shared : SharedState .Yul} {store : VarStore} {co : Option YulContract}
    {x y d : Option Nat} {c : YulContract} {f : YulFunctionName} (h : HasMulDiv x y d c f) {n : Nat}
    (hn : 50 ≤ n) {a b e : Nat} {args : List UInt256} (hargs : Arguments [(x, a), (y, b), (d, e)] args)
    (hcode : (shared.accountMap.find? shared.executionEnv.codeOwner).map (fun a => co.getD a.code)
      = some c) :
    call n args (some f) co (.Ok shared store)
      = if e = 0 then .error (.Revert (panicData panicDivision))
        else if a * b / e
            < 115792089237316195423570985008687907853269984665640564039457584007913129639936 then
          .ok (.Ok shared store, [.ofNat (a * b / e)])
        else .error (.Revert (panicData panicOverflow)) := by
  obtain ⟨acc, hacc, hc⟩ := Option.map_eq_some_iff.1 hcode
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  subst hc
  cases h with
  | inline fs shift hf hs =>
    obtain ⟨ha, hb, ho⟩ := operands_of_arguments hs ["var_denominator"] hargs
    obtain ⟨he, hd⟩ := divisor_of_arguments hargs
    exact call_mulDiv k ha hb he hacc hf .inline ho hd
  | byCall fs shift helper hf hw hs =>
    obtain ⟨ha, hb, ho⟩ := operands_of_arguments hs ["var_denominator"] hargs
    obtain ⟨he, hd⟩ := divisor_of_arguments hargs
    exact call_mulDiv k ha hb he hacc hf (.byCall hw) ho hd
  | constant fs shift d hf hs hd =>
    obtain ⟨ha, hb, ho⟩ := operands_of_arguments hs [] hargs
    rw [List.append_nil] at ho
    have he : e = d.value := by
      cases fs <;> cases hargs <;> rename_i h <;> cases h <;> rename_i h <;> cases h <;> rfl
    subst he
    rw [ite_eq_right (Nat.ne_of_gt (Divisor.value_pos hd))]
    exact call_mulDivConstant k ha hb hacc hf ho hd

end Ratsol.Yul.MulDiv
