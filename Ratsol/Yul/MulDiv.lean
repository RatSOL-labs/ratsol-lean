import Ratsol.Abi.PanicLibrary
import Ratsol.Math.MulDiv
import Ratsol.Yul.Checked

/-!
# OpenZeppelin's `Math.mulDiv`, as `solc` compiles it

`fun_mulDiv(x, y, d)` in `solc` 0.8.39's optimized Yul is `Math.mulDiv(x, y, d)` of OpenZeppelin
Contracts 5.7. `call_mulDiv` proves what a call of it does, from any storage, memory and variables,
with fuel at least 50:

* `d = 0`: it reverts with `Panic(0x12)`;
* `⌊x * y / d⌋` does not fit in 256 bits: it reverts with `Panic(0x11)`;
* otherwise it returns `⌊x * y / d⌋` and changes nothing.

The theorem is about a function definition, `mulDivDef`, not about a name: it applies to a contract
whose function table holds exactly this definition, which the kernel checks for each compilation
(`kernel_rfl`). Two forms are covered, which differ in how the product is divided when it fits in
one word: with the check for a zero divisor written out (`divideInline`), or, when the
contract has other divisions, by a call of `solc`'s helper function for them (`divideByCall`).

When every caller passes the same constant, `solc` specializes the function: the constant takes the
place of the parameter. A constant factor, as in `mulDiv(x, 1e18, d)`, is covered here (`Factors`): the
proof runs the body with any expressions for `x` and `y` that have the right values. A constant
divisor, as in `mulDiv(x, rate, 10000)`, changes the body, and is covered by
`Ratsol.Yul.MulDivConstant`. Other versions of OpenZeppelin can compile to other definitions.

The proof has two parts. Symbolic execution on arbitrary words gives the result as a word expression
(`quotientWord`); the lemmas of `Ratsol.Math.MulDiv` then give its value.
-/

namespace Ratsol.Yul.MulDiv

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Abi Ratsol.Math Ratsol

/-! ## The code -/

/-- A constant operand, in the ways `solc` writes one. -/
inductive Constant where
  /-- `n` -/
  | lit (n : Nat)
  /-- `not(n)` -/
  | not (n : Nat)
  /-- `shl(k, n)` -/
  | shl (k n : Nat)
  /-- `not(shl(k, n))` -/
  | notShl (k n : Nat)
  /-- `sub(shl(k, n), m)` -/
  | shlSub (k n m : Nat)
  deriving BEq, Repr, Lean.ToExpr

def Constant.expr : Constant → Expr
  | .lit n => .Lit (.ofNat n)
  | .not n => .Call (.inl .NOT) [.Lit (.ofNat n)]
  | .shl k n => .Call (.inl .SHL) [.Lit (.ofNat k), .Lit (.ofNat n)]
  | .notShl k n => .Call (.inl .NOT) [.Call (.inl .SHL) [.Lit (.ofNat k), .Lit (.ofNat n)]]
  | .shlSub k n m =>
    .Call (.inl .SUB) [.Call (.inl .SHL) [.Lit (.ofNat k), .Lit (.ofNat n)], .Lit (.ofNat m)]

def Constant.word : Constant → UInt256
  | .lit n => .ofNat n
  | .not n => (UInt256.ofNat n).lnot
  | .shl k n => (UInt256.ofNat n).shiftLeft (.ofNat k)
  | .notShl k n => ((UInt256.ofNat n).shiftLeft (.ofNat k)).lnot
  | .shlSub k n m => ((UInt256.ofNat n).shiftLeft (.ofNat k)).sub (.ofNat m)

/-- The factors `x` and `y`: parameters of the function, or a constant in place of one of them, when
every caller passes the same. -/
inductive Factors where
  | params
  | constantX (c : Constant)
  | constantY (c : Constant)
  deriving BEq, Repr, Lean.ToExpr

/-- The parameters of the function that are factors. -/
def Factors.names : Factors → List Identifier
  | .params => ["var_x", "var_y"]
  | .constantX _ => ["var_y"]
  | .constantY _ => ["var_x"]

def Factors.x : Factors → Expr
  | .constantX c => c.expr
  | _ => .Var "var_x"

def Factors.y : Factors → Expr
  | .constantY c => c.expr
  | _ => .Var "var_y"

/-- The factor that is a parameter, when the other is a constant. -/
def Factors.variable : Factors → Expr
  | .constantX _ => .Var "var_y"
  | _ => .Var "var_x"

/-- The low word of the product: `mul(x, y)`, or a shift by `k` when the constant factor is `2 ^ k`. -/
def lowProduct (fs : Factors) : Option Nat → Expr
  | none => .Call (.inl .MUL) [fs.x, fs.y]
  | some k => .Call (.inl .SHL) [.Lit (.ofNat k), fs.variable]

/-- The start of the body: the residue of the product and its low word, and their difference. -/
def residues (fs : Factors) (shift : Option Nat) : List Stmt := [
  <s var_result := 0>,
  .Let ["usr$mm"] (some (.Call (.inl .MULMOD) [fs.x, fs.y, <<not(0)>>])),
  .Let ["var_low"] (some (lowProduct fs shift)),
  <s let _1 := lt(usr$mm, var_low)>,
  <s let _2 := sub(usr$mm, var_low)>]

/-- The 512-bit product, as `var_high` and `var_low`. -/
def product (fs : Factors) (shift : Option Nat) : List Stmt :=
  residues fs shift ++ [<s let var_high := sub(_2, _1)>]

/-- The division of a product that fits in one word, with the check for a zero divisor inlined. -/
def divideInline : List Stmt := [
  <s if iszero(var_denominator) {
       mstore(0, shl(224, 0x4e487b71))
       mstore(4, 0x12)
       revert(0, 0x24)
     }>,
  <s var_result := div(var_low, var_denominator)>,
  <s leave>]

/-- The division of a product that fits in one word, by `solc`'s helper function, called `helper`:
`wrapping_div_uint256`, or `checked_div_uint256` when the contract also divides outside an
`unchecked` block (the two are the same function, and `solc` keeps one of them). -/
def divideByCall (helper : YulFunctionName) : List Stmt := [
  .Let ["var_result"] (some (.Call (.inr helper) [.Var "var_low", .Var "var_denominator"])),
  <s leave>]

/-- The rest of the body: the check that the quotient fits, then the 512-bit division. -/
def divideWide (fs : Factors) : List Stmt := [
  <s if iszero(gt(var_denominator, var_high)) {
       mstore(0, 0x4e487b71)
       mstore(0x20, xor(0x11, mul(3, iszero(var_denominator))))
       revert(0x1c, 0x24)
     }>,
  .Let ["var_remainder"] (some (.Call (.inl .MULMOD) [fs.x, fs.y, .Var "var_denominator"])),
  <s let expr := and(var_denominator, sub(0, var_denominator))>,
  <s let var_denominator_1 := div(var_denominator, expr)>,
  <s let expr_1 := xor(mul(0x03, var_denominator_1), 0x02)>,
  <s let expr_2 := mul(expr_1, sub(0x02, mul(var_denominator_1, expr_1)))>,
  <s let expr_3 := mul(expr_2, sub(0x02, mul(var_denominator_1, expr_2)))>,
  <s let expr_4 := mul(expr_3, sub(0x02, mul(var_denominator_1, expr_3)))>,
  <s let expr_5 := mul(expr_4, sub(0x02, mul(var_denominator_1, expr_4)))>,
  <s let expr_6 := mul(expr_5, sub(0x02, mul(var_denominator_1, expr_5)))>,
  <s var_result := mul(
       or(div(sub(var_low, var_remainder), expr),
          mul(sub(var_high, gt(var_remainder, var_low)), add(div(sub(0, expr), expr), 1))),
       mul(expr_6, sub(0x02, mul(var_denominator_1, expr_6))))>]

/-- `fun_mulDiv`, with `divide` for the division of a product that fits in one word. -/
def mulDivDef (fs : Factors) (shift : Option Nat) (divide : List Stmt) : FunctionDefinition :=
  .Def (fs.names ++ ["var_denominator"]) ["var_result"]
    (product fs shift ++ .If <<eq(_2, _1)>> divide :: divideWide fs)

/-- `solc`'s helper for a division, which checks the divisor in an `unchecked` block too. -/
def wrappingDivDef : FunctionDefinition := <f
  function wrapping_div_uint256(x, y) -> r
  {
    if iszero(y)
    {
      mstore(0, shl(224, 0x4e487b71))
      mstore(4, 0x12)
      revert(0, 0x24)
    }
    r := div(x, y)
  }>

/-! ## The result as a word expression -/

/-- `mulmod(x, y, not(0))`. -/
def residueWord (x y : UInt256) : UInt256 := x.mulMod y (.ofNat (2 ^ 256 - 1))

/-- `_2`: the residues' difference, before the borrow. -/
def differenceWord (x y : UInt256) : UInt256 := (residueWord x y).sub (x.mul y)

/-- `_1`: whether that difference borrows. -/
def borrowWord (x y : UInt256) : UInt256 := (residueWord x y).lt (x.mul y)

/-- `var_high`. -/
def highWord (x y : UInt256) : UInt256 := (differenceWord x y).sub (borrowWord x y)

/-- `expr`: the largest power of two that divides `d`. -/
def twosWord (d : UInt256) : UInt256 := d.land ((UInt256.ofNat 0).sub d)

/-- `var_denominator_1`: the odd part of `d`. -/
def oddWord (d : UInt256) : UInt256 := d.div (twosWord d)

/-- `i * (2 - o * i)`. -/
def stepWord (o i : UInt256) : UInt256 := i.mul ((UInt256.ofNat 2).sub (o.mul i))

/-- The inverse of the odd part: the seed, then six steps. -/
def inverseWord (o : UInt256) : UInt256 :=
  stepWord o (stepWord o (stepWord o (stepWord o (stepWord o (stepWord o
    (((UInt256.ofNat 3).mul o).xor (.ofNat 2)))))))

/-- The product minus the remainder, divided by the power of two, modulo `2 ^ 256`. -/
def shiftedWord (x y d : UInt256) : UInt256 :=
  (((x.mul y).sub (x.mulMod y d)).div (twosWord d)).lor
    (((highWord x y).sub ((x.mulMod y d).gt (x.mul y))).mul
      ((((UInt256.ofNat 0).sub (twosWord d)).div (twosWord d)).add (.ofNat 1)))

/-- `var_result` at the end of the body. -/
def quotientWord (x y d : UInt256) : UInt256 := (shiftedWord x y d).mul (inverseWord (oddWord d))

/-! ## Its value -/

section Value

variable {x y d : Nat}

theorem residueWord_ofNat (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    residueWord (.ofNat x) (.ofNat y) = .ofNat (x * y % (2 ^ 256 - 1)) := by
  simp only [residueWord, UInt256.mulMod_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    show (2 ^ 256 - 1) % 2 ^ 256 = 2 ^ 256 - 1 by omega]
  exact ite_eq_right (by omega)

/-- The high word of the product, and when it is zero, as the code tests it. -/
theorem highWord_ofNat (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    highWord (.ofNat x) (.ofNat y) = .ofNat (x * y / 2 ^ 256) ∧
      (differenceWord (.ofNat x) (.ofNat y)).eq (borrowWord (.ofNat x) (.ofNat y))
        = if x * y / 2 ^ 256 = 0 then .ofNat 1 else .ofNat 0 := by
  have h := high_eq hx hy
  have hle : x * y ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) := Nat.mul_le_mul (by omega) (by omega)
  simp only [highWord, differenceWord, borrowWord, residueWord_ofNat hx hy, UInt256.mul_ofNat,
    UInt256.sub_ofNat, UInt256.lt_ofNat]
  generalize x * y = p at *
  generalize p % (2 ^ 256 - 1) = m at *
  constructor
  · split <;> simp only [UInt256.sub_ofNat, UInt256.ofNat_eq_ofNat] <;> split at h <;> omega
  · split <;> simp only [UInt256.eq_ofNat] <;> split at h <;> congr 1 <;> apply propext <;> omega

/-- `d & -d`, for `d = 2 ^ k * o` with `o` odd. -/
theorem twosWord_ofNat {k m : Nat} (hd : 2 ^ k * (2 * m + 1) < 2 ^ 256) :
    twosWord (.ofNat (2 ^ k * (2 * m + 1))) = .ofNat (2 ^ k) := by
  have hpos : 0 < 2 ^ k * (2 * m + 1) := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
  have h := land_neg hd
  simp only [twosWord, UInt256.sub_ofNat, UInt256.land_ofNat]
  generalize 2 ^ k * (2 * m + 1) = d at *
  rw [Nat.mod_mod, Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt hd,
    Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos 256) hpos), h]

theorem oddWord_ofNat {k m : Nat} (hk : 2 ^ k < 2 ^ 256) (hd : 2 ^ k * (2 * m + 1) < 2 ^ 256) :
    oddWord (.ofNat (2 ^ k * (2 * m + 1))) = .ofNat (2 * m + 1) := by
  rw [oddWord, twosWord_ofNat hd, UInt256.div_ofNat, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hk,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]

theorem stepWord_ofNat (o i : Nat) : stepWord (.ofNat o) (.ofNat i) = .ofNat (newtonStep o i) := by
  simp only [stepWord, newtonStep, UInt256.mul_ofNat, UInt256.sub_ofNat, Nat.mod_mod,
    show 2 % 2 ^ 256 = 2 from rfl]

theorem inverseWord_ofNat (o : Nat) : inverseWord (.ofNat o) = .ofNat (inverse o) := by
  simp only [inverseWord, inverse, UInt256.mul_ofNat, UInt256.xor_ofNat, stepWord_ofNat,
    Nat.mod_mod, show 2 % 2 ^ 256 = 2 from rfl]

/-- The exact number `x * y - x * y % d` divided by `2 ^ k`, modulo `2 ^ 256`. -/
theorem shiftedWord_ofNat {k m : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hk : k < 256)
    (hd : 2 ^ k * (2 * m + 1) < 2 ^ 256)
    (hfit : x * y / 2 ^ 256 < 2 ^ k * (2 * m + 1)) :
    shiftedWord (.ofNat x) (.ofNat y) (.ofNat (2 ^ k * (2 * m + 1)))
      = .ofNat (x * y / (2 ^ k * (2 * m + 1)) * (2 * m + 1) % 2 ^ 256) := by
  have hk' : 2 ^ k < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) hk
  have hpos : 0 < 2 ^ k * (2 * m + 1) := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
  have hflip := flip_twos hk
  have hq : 2 ^ k * (x * y / (2 ^ k * (2 * m + 1)) * (2 * m + 1))
      = x * y - x * y % (2 ^ k * (2 * m + 1)) := by
    have := Nat.div_add_mod (x * y) (2 ^ k * (2 * m + 1))
    rw [← Nat.mul_assoc, Nat.mul_right_comm]
    omega
  have hr := Nat.mod_lt (x * y) hpos
  have hrle := Nat.mod_le (x * y) (2 ^ k * (2 * m + 1))
  simp only [shiftedWord, (highWord_ofNat hx hy).1, twosWord_ofNat hd, UInt256.mulMod_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hd, Nat.ne_of_gt hpos, ite_false,
    UInt256.mul_ofNat, UInt256.gt_ofNat]
  have hh : x * y / 2 ^ 256 < 2 ^ 256 := Nat.lt_trans hfit hd
  generalize x * y / (2 ^ k * (2 * m + 1)) * (2 * m + 1) = q at *
  generalize 2 ^ k * (2 * m + 1) = d at *
  generalize x * y = p at *
  generalize p % d = r at *
  -- the exact number, in two words
  obtain ⟨h, l, hl, hhl, hp, e1, e2⟩ : ∃ h l, l < 2 ^ 256 ∧ h < 2 ^ 256 ∧ h * 2 ^ 256 + l = p - r ∧
      (UInt256.ofNat (p % 2 ^ 256)).sub (.ofNat r) = .ofNat l ∧
      (UInt256.ofNat (p / 2 ^ 256)).sub
        (if p % 2 ^ 256 % 2 ^ 256 < r % 2 ^ 256 then .ofNat 1 else .ofNat 0) = .ofNat h := by
    by_cases c : p % 2 ^ 256 < r
    · refine ⟨p / 2 ^ 256 - 1, p % 2 ^ 256 + 2 ^ 256 - r, by omega, by omega, by omega, ?_, ?_⟩
      · rw [UInt256.sub_ofNat, UInt256.ofNat_eq_ofNat]; omega
      · rw [ite_eq_left (by omega), UInt256.sub_ofNat, UInt256.ofNat_eq_ofNat]; omega
    · refine ⟨p / 2 ^ 256, p % 2 ^ 256 - r, by omega, by omega, by omega, ?_, ?_⟩
      · rw [UInt256.sub_ofNat, UInt256.ofNat_eq_ofNat]; omega
      · rw [ite_eq_right (by omega), UInt256.sub_ofNat, UInt256.ofNat_eq_ofNat]; omega
  have e3 : (((UInt256.ofNat 0).sub (.ofNat (2 ^ k))).div (.ofNat (2 ^ k))).add (.ofNat 1)
      = .ofNat (2 ^ (256 - k) % 2 ^ 256) := by
    rw [UInt256.sub_ofNat, UInt256.div_ofNat, UInt256.add_ofNat, Nat.mod_mod, Nat.zero_mod,
      Nat.zero_add, Nat.mod_eq_of_lt hk',
      Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos 256) (Nat.two_pow_pos k)), hflip]
  rw [e1, e2, e3, UInt256.div_ofNat, UInt256.mul_ofNat, UInt256.lor_ofNat, Nat.mod_eq_of_lt hl,
    Nat.mod_eq_of_lt hk', Nat.mod_mod,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hl), shift_in hk hl, hp, ← hq,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]

/-- `shiftedWord` as `solc` writes it when the divisor is a constant: with shifts by constants. -/
theorem shiftsWord_ofNat {k m : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hk0 : 0 < k)
    (hk : k < 256) (hd : 2 ^ k * (2 * m + 1) < 2 ^ 256)
    (hfit : x * y / 2 ^ 256 < 2 ^ k * (2 * m + 1)) :
    ((((UInt256.ofNat x).mul (.ofNat y)).sub
        ((UInt256.ofNat x).mulMod (.ofNat y) (.ofNat (2 ^ k * (2 * m + 1))))).shiftRight (.ofNat k)).lor
      (((highWord (.ofNat x) (.ofNat y)).sub
        (((UInt256.ofNat x).mulMod (.ofNat y) (.ofNat (2 ^ k * (2 * m + 1)))).gt
          ((UInt256.ofNat x).mul (.ofNat y)))).shiftLeft (.ofNat (256 - k)))
      = .ofNat (x * y / (2 ^ k * (2 * m + 1)) * (2 * m + 1) % 2 ^ 256) := by
  have hk' : 2 ^ k < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) hk
  have hk'' : 2 ^ (256 - k) < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [← shiftedWord_ofNat hx hy hk hd hfit, shiftedWord, twosWord_ofNat hd]
  congr 1
  · obtain ⟨a, ha, h⟩ := UInt256.exists_ofNat (((UInt256.ofNat x).mul (.ofNat y)).sub
      ((UInt256.ofNat x).mulMod (.ofNat y) (.ofNat (2 ^ k * (2 * m + 1)))))
    rw [h, UInt256.shiftRight_ofNat, UInt256.div_ofNat, Nat.mod_eq_of_lt hk',
      Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide)), ite_eq_right (by omega),
      Nat.shiftRight_eq_div_pow]
  · obtain ⟨a, ha, h⟩ := UInt256.exists_ofNat ((highWord (.ofNat x) (.ofNat y)).sub
      (((UInt256.ofNat x).mulMod (.ofNat y) (.ofNat (2 ^ k * (2 * m + 1)))).gt
        ((UInt256.ofNat x).mul (.ofNat y))))
    rw [h, UInt256.sub_ofNat, UInt256.div_ofNat, UInt256.add_ofNat, Nat.mod_mod, Nat.zero_mod,
      Nat.zero_add, Nat.mod_eq_of_lt hk',
      Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos 256) (Nat.two_pow_pos k)),
      flip_twos hk, UInt256.mul_ofNat,
      UInt256.shiftLeft_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le 256 k) (by decide)),
      ite_eq_right (by omega), Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mod_eq_of_lt hk'']

/-- `x * y` minus the remainder by an odd `d`, modulo `2 ^ 256`: a multiple of `d`. -/
theorem exactWord_ofNat (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hd0 : 0 < d) (hd : d < 2 ^ 256) :
    ((UInt256.ofNat x).mul (.ofNat y)).sub ((UInt256.ofNat x).mulMod (.ofNat y) (.ofNat d))
      = .ofNat (x * y / d * d % 2 ^ 256) := by
  have h := Nat.div_add_mod (x * y) d
  have hr := Nat.mod_lt (x * y) hd0
  rw [Nat.mul_comm] at h
  simp only [UInt256.mul_ofNat, UInt256.mulMod_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    Nat.mod_eq_of_lt hd, Nat.ne_of_gt hd0, ite_false, UInt256.sub_ofNat, UInt256.ofNat_eq_ofNat]
  generalize x * y / d * d = q at *
  generalize x * y % d = m at *
  omega

/-- The word the 512-bit path returns is the quotient, when it fits. -/
theorem quotientWord_ofNat (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hd : d < 2 ^ 256)
    (hfit : x * y / 2 ^ 256 < d) :
    quotientWord (.ofNat x) (.ofNat y) (.ofNat d) = .ofNat (x * y / d) := by
  obtain ⟨k, m, rfl⟩ := exists_two_pow_mul_odd (Nat.zero_lt_of_lt hfit)
  have hle : 2 ^ k ≤ 2 ^ k * (2 * m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hk : k < 256 := (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt hle hd)
  have hq := (div_lt_iff (p := x * y) (Nat.zero_lt_of_lt hfit)).2 hfit
  rw [quotientWord, shiftedWord_ofNat hx hy hk hd hfit, oddWord_ofNat (Nat.lt_of_le_of_lt hle hd) hd,
    inverseWord_ofNat, UInt256.mul_ofNat, exact_div hq (inverse_eq (by omega))]

end Value

/-! ## The operands of a call

The factors are parameters or constants, so the body reads them by expressions that differ between
compilations. The proofs below run it with any expressions that have the right values.
-/

/-- The variables a call starts with: the parameters, with the arguments as their values. -/
def argStore (names : List Identifier) (args : List UInt256) : VarStore :=
  (names.zip args).foldr (fun p store => Finmap.insert p.1 p.2 store) ∅

theorem initcall_ok (names : List Identifier) (args : List UInt256) (shared : SharedState .Yul)
    (store : VarStore) :
    State.initcall names args (.Ok shared store) = .Ok shared (argStore names args) := by
  change List.foldr (fun (p : Identifier × UInt256) s => State.insert p.1 p.2 s)
    (.Ok shared ∅) (names.zip args) = _
  unfold argStore
  induction names.zip args with
  | nil => rfl
  | cons p l ih => rw [List.foldr_cons, ih, List.foldr_cons]; rfl

/-- The parameters have the same values in `store` as in `start`. -/
def Agrees (store start : VarStore) : Prop :=
  ∀ name ∈ ["var_x", "var_y", "var_denominator"], store.lookup name = start.lookup name

@[simp] theorem agrees_refl (start : VarStore) : Agrees start start := fun _ _ => rfl

/-- Setting another variable changes no parameter. -/
@[simp] theorem agrees_insert {store start : VarStore} {name : Identifier} {v : UInt256}
    (hname : name ∉ ["var_x", "var_y", "var_denominator"]) :
    Agrees (store.insert name v) start ↔ Agrees store start := by
  refine forall₂_congr fun m hm => ?_
  have hne : m ≠ name := fun h => hname (h ▸ hm)
  rw [Finmap.lookup_insert_of_ne _ hne]

/-- The expression `e` has the value `v` as long as the parameters are as in `start`. -/
def Reads (start : VarStore) (e : Expr) (v : UInt256) : Prop :=
  ∀ (n : Nat) (co : Option YulContract) (shared : SharedState .Yul) (store : VarStore),
    10 ≤ n → Agrees store start → eval n e co (.Ok shared store) = .ok (.Ok shared store, v)

/-- `yul_exec` where the values of the operands are hypotheses such as `Reads`. -/
syntax "run_body" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic
macro_rules
  | `(tactic| run_body [$extra,*]) => `(tactic|
      yul_exec_core (config := { maxSteps := 2000000 })
        (disch := first | decide | assumption | simp) [$extra,*])

theorem reads_constant (start : VarStore) (c : Constant) : Reads start c.expr c.word := by
  intro n co shared store hn _
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases c <;> simp only [Constant.expr, Constant.word] <;> yul_exec

theorem reads_parameter {start : VarStore} {name : Identifier} {v : UInt256}
    (hname : name ∈ ["var_x", "var_y", "var_denominator"]) (h : start.lookup name = some v) :
    Reads start (.Var name) v := by
  intro n co shared store hn hs
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h' := (hs name hname).trans h
  have hm : name ∈ store := Finmap.mem_of_lookup_eq_some h'
  yul_exec [h', hm]

/-- With the variables `start`, the factors are `x` and `y`, and `var_low` is set to the low word of
their product. -/
structure Operands (fs : Factors) (shift : Option Nat) (start : VarStore) (x y : UInt256) : Prop where
  readsX : Reads start fs.x x
  readsY : Reads start fs.y y
  low : ∀ (n : Nat) (co : Option YulContract) (shared : SharedState .Yul) (store : VarStore),
    20 ≤ n → Agrees store start →
      exec n (.Let ["var_low"] (some (lowProduct fs shift))) co (.Ok shared store)
        = .ok (.Ok shared (Finmap.insert "var_low" (x.mul y) store))

theorem Operands.mul {fs : Factors} {start : VarStore} {x y : UInt256} (hx : Reads start fs.x x)
    (hy : Reads start fs.y y) : Operands fs none start x y where
  readsX := hx
  readsY := hy
  low n co shared store hn hs := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Reads] at hx hy
    simp only [lowProduct]
    run_body [hx, hy]

theorem Operands.shl {fs : Factors} {start : VarStore} {x y v : UInt256} {k : Nat}
    (hx : Reads start fs.x x) (hy : Reads start fs.y y) (hv : Reads start fs.variable v)
    (hk : v.shiftLeft (.ofNat k) = x.mul y) : Operands fs (some k) start x y where
  readsX := hx
  readsY := hy
  low n co shared store hn hs := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Reads] at hv
    simp only [lowProduct]
    run_body [hv, hk]

/-! ## Calls -/

section Call

variable {shared : SharedState .Yul} {store : VarStore} {co : Option YulContract}
  {acc : Account .Yul} {f : String} {divide : List Stmt} {fs : Factors} {shift : Option Nat}
  {args : List UInt256} {x y d : UInt256}

/-- `solc`'s own panic, in the form symbolic execution leaves it in. -/
private theorem panic_revert (ms : MachineState) (code : Nat) :
    (((ms.mstore (.ofNat 0)
      (.ofNat 0x4e487b7100000000000000000000000000000000000000000000000000000000)).mstore (.ofNat 4)
      (.ofNat code)).evmRevert (.ofNat 0) (.ofNat 36)).H_return = panicData code := by
  have h := panic_H_return ms code
  simp only [panicSelector, Nat.reducePow, Nat.reduceMul] at h
  exact h

/-- The product does not fit in one word and the quotient does: the call returns `quotientWord`. -/
theorem call_wide (fuel : Nat)
    (hacc : shared.accountMap.find? shared.executionEnv.codeOwner = some acc)
    (hf : (co.getD acc.code).functions.lookup f = some (mulDivDef fs shift divide))
    (ho : Operands fs shift (argStore (fs.names ++ ["var_denominator"]) args) x y)
    (hd : Reads (argStore (fs.names ++ ["var_denominator"]) args) (.Var "var_denominator") d)
    (hhigh : (differenceWord x y).eq (borrowWord x y) = .ofNat 0)
    (hfit : d.gt (highWord x y) = .ofNat 1) :
    call (fuel + 50) args (some f) co (.Ok shared store)
      = .ok (.Ok shared store, [quotientWord x y d]) := by
  obtain ⟨hx, hy, hlow⟩ := ho
  simp only [highWord, differenceWord, borrowWord, residueWord, Nat.reducePow, Nat.reduceSub]
    at hhigh hfit
  rw [call]
  simp only [Yul.State.sharedState, Yul.State.executionEnv, hacc, hf, mulDivDef,
    FunctionDefinition.params, FunctionDefinition.body, FunctionDefinition.rets, initcall_ok]
  generalize argStore (fs.names ++ ["var_denominator"]) args = start at *
  simp only [Reads] at hx hy hd
  simp only [product, residues, divideWide, List.cons_append, List.nil_append]
  run_body [hx, hy, hlow, hd, hhigh, hfit]
  rfl

/-- The quotient does not fit in one word, or `d = 0` and the product does not fit: the call reverts
with the panic code `c` that the code computes. -/
theorem call_tooLarge (fuel c : Nat)
    (hacc : shared.accountMap.find? shared.executionEnv.codeOwner = some acc)
    (hf : (co.getD acc.code).functions.lookup f = some (mulDivDef fs shift divide))
    (ho : Operands fs shift (argStore (fs.names ++ ["var_denominator"]) args) x y)
    (hd : Reads (argStore (fs.names ++ ["var_denominator"]) args) (.Var "var_denominator") d)
    (hhigh : (differenceWord x y).eq (borrowWord x y) = .ofNat 0)
    (hfit : d.gt (highWord x y) = .ofNat 0)
    (hc : (UInt256.ofNat 0x11).xor ((UInt256.ofNat 3).mul d.isZero) = .ofNat c) :
    call (fuel + 50) args (some f) co (.Ok shared store) = .error (.Revert (panicData c)) := by
  obtain ⟨hx, hy, hlow⟩ := ho
  simp only [highWord, differenceWord, borrowWord, residueWord, Nat.reducePow, Nat.reduceSub]
    at hhigh hfit
  rw [call]
  simp only [Yul.State.sharedState, Yul.State.executionEnv, hacc, hf, mulDivDef,
    FunctionDefinition.params, FunctionDefinition.body, FunctionDefinition.rets, initcall_ok]
  generalize argStore (fs.names ++ ["var_denominator"]) args = start at *
  simp only [Reads] at hx hy hd
  simp only [product, residues, divideWide, List.cons_append, List.nil_append]
  run_body [hx, hy, hlow, hd, hhigh, hfit, hc]
  exact panicLibrary_H_return _ c
/-- The product fits in one word, division written out. -/
theorem call_narrow_inline (fuel : Nat)
    (hacc : shared.accountMap.find? shared.executionEnv.codeOwner = some acc)
    (hf : (co.getD acc.code).functions.lookup f = some (mulDivDef fs shift divideInline))
    (ho : Operands fs shift (argStore (fs.names ++ ["var_denominator"]) args) x y)
    (hd : Reads (argStore (fs.names ++ ["var_denominator"]) args) (.Var "var_denominator") d)
    (hhigh : (differenceWord x y).eq (borrowWord x y) = .ofNat 1) :
    (d.isZero = .ofNat 0 → call (fuel + 50) args (some f) co (.Ok shared store)
      = .ok (.Ok shared store, [(x.mul y).div d])) ∧
    (d.isZero = .ofNat 1 → call (fuel + 50) args (some f) co (.Ok shared store)
      = .error (.Revert (panicData panicDivision))) := by
  obtain ⟨hx, hy, hlow⟩ := ho
  simp only [differenceWord, borrowWord, residueWord, Nat.reducePow, Nat.reduceSub] at hhigh
  constructor <;> intro hzero <;> rw [call] <;>
    simp only [Yul.State.sharedState, Yul.State.executionEnv, hacc, hf, mulDivDef,
      FunctionDefinition.params, FunctionDefinition.body, FunctionDefinition.rets, initcall_ok] <;>
    generalize argStore (fs.names ++ ["var_denominator"]) args = start at * <;>
    simp only [Reads] at hx hy hd <;>
    simp only [product, residues, divideInline, List.cons_append, List.nil_append] <;>
    run_body [hx, hy, hlow, hd, hhigh, hzero]
  · exact panic_revert _ _

/-- The product fits in one word, division by `solc`'s helper. -/
theorem call_narrow_byCall {helper : YulFunctionName} (fuel : Nat)
    (hacc : shared.accountMap.find? shared.executionEnv.codeOwner = some acc)
    (hf : (co.getD acc.code).functions.lookup f = some (mulDivDef fs shift (divideByCall helper)))
    (hw : (co.getD acc.code).functions.lookup helper = some wrappingDivDef)
    (ho : Operands fs shift (argStore (fs.names ++ ["var_denominator"]) args) x y)
    (hd : Reads (argStore (fs.names ++ ["var_denominator"]) args) (.Var "var_denominator") d)
    (hhigh : (differenceWord x y).eq (borrowWord x y) = .ofNat 1) :
    (d.isZero = .ofNat 0 → call (fuel + 50) args (some f) co (.Ok shared store)
      = .ok (.Ok shared store, [(x.mul y).div d])) ∧
    (d.isZero = .ofNat 1 → call (fuel + 50) args (some f) co (.Ok shared store)
      = .error (.Revert (panicData panicDivision))) := by
  obtain ⟨hx, hy, hlow⟩ := ho
  simp only [differenceWord, borrowWord, residueWord, Nat.reducePow, Nat.reduceSub] at hhigh
  constructor <;> intro hzero <;> rw [call] <;>
    simp only [Yul.State.sharedState, Yul.State.executionEnv, hacc, hf, mulDivDef,
      FunctionDefinition.params, FunctionDefinition.body, FunctionDefinition.rets, initcall_ok] <;>
    generalize argStore (fs.names ++ ["var_denominator"]) args = start at * <;>
    simp only [Reads] at hx hy hd <;>
    simp only [product, residues, divideByCall, List.cons_append, List.nil_append] <;>
    run_body [hx, hy, hlow, hd, hhigh, hzero, hacc, hw, wrappingDivDef]
  · exact panic_revert _ _

/-- How `fun_mulDiv` divides a product that fits in one word, in the contract with functions `fs`:
the check written out, or a call of a helper, which must then be `solc`'s. -/
inductive Divides (fs : Finmap (fun _ : YulFunctionName => FunctionDefinition)) :
    List Stmt → Prop where
  | inline : Divides fs divideInline
  | byCall {helper : YulFunctionName} (h : fs.lookup helper = some wrappingDivDef) :
    Divides fs (divideByCall helper)

/-- What a call of `fun_mulDiv` with the operands `x`, `y` and `d` does, with fuel at least 50: it reverts with `Panic(0x12)` if `d`
is zero and with `Panic(0x11)` if `⌊x * y / d⌋` does not fit in 256 bits, and otherwise returns
`⌊x * y / d⌋` and leaves the state as it was. `code` is the code the call runs in. -/
theorem call_mulDiv (fuel : Nat) {x y d : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256)
    (hd : d < 2 ^ 256)
    (hacc : shared.accountMap.find? shared.executionEnv.codeOwner = some acc)
    (hf : (co.getD acc.code).functions.lookup f = some (mulDivDef fs shift divide))
    (hdiv : Divides (co.getD acc.code).functions divide)
    (ho : Operands fs shift (argStore (fs.names ++ ["var_denominator"]) args) (.ofNat x) (.ofNat y))
    (hdr : Reads (argStore (fs.names ++ ["var_denominator"]) args) (.Var "var_denominator")
      (.ofNat d)) :
    call (fuel + 50) args (some f) co (.Ok shared store)
      = if d = 0 then .error (.Revert (panicData panicDivision))
        else if x * y / d < 2 ^ 256 then .ok (.Ok shared store, [.ofNat (x * y / d)])
        else .error (.Revert (panicData panicOverflow)) := by
  obtain ⟨hhigh, heq⟩ := highWord_ofNat hx hy
  have hlt : x * y / 2 ^ 256 < 2 ^ 256 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact Nat.mul_lt_mul'' hx hy
  have hzero := UInt256.isZero_ofNat d
  rw [Nat.mod_eq_of_lt hd] at hzero
  have hgt : (UInt256.ofNat d).gt (highWord (.ofNat x) (.ofNat y))
      = if x * y / 2 ^ 256 < d then .ofNat 1 else .ofNat 0 := by
    rw [hhigh, UInt256.gt_ofNat, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hlt]
  by_cases hh : x * y / 2 ^ 256 = 0
  · -- the product fits in one word
    rw [ite_eq_left hh] at heq
    have hp : x * y < 2 ^ 256 := by omega
    have hn : ((UInt256.ofNat d).isZero = .ofNat 0 →
          call (fuel + 50) args (some f) co (.Ok shared store)
            = .ok (.Ok shared store, [((UInt256.ofNat x).mul (.ofNat y)).div (.ofNat d)])) ∧
        ((UInt256.ofNat d).isZero = .ofNat 1 →
          call (fuel + 50) args (some f) co (.Ok shared store)
            = .error (.Revert (panicData panicDivision))) := by
      cases hdiv with
      | inline => exact call_narrow_inline fuel hacc hf ho hdr heq
      | byCall hw => exact call_narrow_byCall fuel hacc hf hw ho hdr heq
    by_cases hd0 : d = 0
    · rw [ite_eq_left hd0] at hzero ⊢
      exact hn.2 hzero
    · rw [ite_eq_right hd0] at hzero ⊢
      rw [ite_eq_left (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hp), hn.1 hzero,
        UInt256.mul_ofNat, UInt256.div_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hd]
  · rw [ite_eq_right hh] at heq
    by_cases hfit : x * y / 2 ^ 256 < d
    · rw [ite_eq_left hfit] at hgt
      have hpos := Nat.zero_lt_of_lt hfit
      rw [ite_eq_right (Nat.ne_of_gt hpos), ite_eq_left ((div_lt_iff hpos).2 hfit),
        call_wide fuel hacc hf ho hdr heq hgt, quotientWord_ofNat hx hy hd hfit]
    · rw [ite_eq_right hfit] at hgt
      by_cases hd0 : d = 0
      · rw [ite_eq_left hd0] at hzero ⊢
        exact call_tooLarge fuel panicDivision hacc hf ho hdr heq hgt (by rw [hzero]; decide)
      · rw [ite_eq_right hd0] at hzero ⊢
        rw [ite_eq_right (fun h => hfit ((div_lt_iff (Nat.pos_of_ne_zero hd0)).1 h))]
        exact call_tooLarge fuel panicOverflow hacc hf ho hdr heq hgt (by rw [hzero]; decide)

end Call

end Ratsol.Yul.MulDiv
