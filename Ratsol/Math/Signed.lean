import Ratsol.Yul.Signed

/-!
# The signed value of a word

A value of Solidity's `intN` is kept as `N` bits in two's complement. `signedValue N x` is the integer
that the `N`-bit number `x` stands for, and `wordOfInt i` is the word that stands for the integer `i`,
modulo `2 ^ 256`. The lemmas give the EVM's signed operations their meaning on integers:

- `sdiv_eq`: `sdiv` is `Int.tdiv`, the quotient rounded toward zero, as in Solidity (`-2 ^ 255 / -1` is
  `2 ^ 255`, whose word is that of `-2 ^ 255`);
- `smod_eq`: `smod` is `Int.tmod`, whose sign is the dividend's, for a divisor that is not zero;
- `mul_eq`: `mul` is the product, modulo `2 ^ 256`: it is the same operation for signed numbers;
- `signextend_eq`: `signextend(k, x)` is the word of the signed value of the low `k + 1` bytes of `x`.
-/

namespace Ratsol.Math

open EvmYul

/-- The integer an `N`-bit number stands for in two's complement. -/
def signedValue (bits x : Nat) : Int :=
  if x < 2 ^ (bits - 1) then x else x - 2 ^ bits

/-- The word of an integer, modulo `2 ^ 256`. -/
def wordOfInt (i : Int) : UInt256 := .ofNat (i % 2 ^ 256).toNat

theorem signedValue_word (x : Nat) :
    signedValue 256 x = if x < 2 ^ 255 then (x : Int) else x - 2 ^ 256 := rfl

/-- A word's signed value is between `-2 ^ 255` and `2 ^ 255 - 1`. -/
theorem signedValue_bounds {x : Nat} (hx : x < 2 ^ 256) :
    -2 ^ 255 ≤ signedValue 256 x ∧ signedValue 256 x < 2 ^ 255 := by
  rw [signedValue_word]; split <;> omega

/-- Two integers have the same word when they differ by a multiple of `2 ^ 256`. -/
theorem wordOfInt_eq_iff {i j : Int} : wordOfInt i = wordOfInt j ↔ i % 2 ^ 256 = j % 2 ^ 256 := by
  unfold wordOfInt
  rw [Ratsol.UInt256.ofNat_eq_ofNat]
  omega

theorem wordOfInt_natCast (x : Nat) : wordOfInt x = .ofNat x := by
  unfold wordOfInt
  rw [Ratsol.UInt256.ofNat_eq_ofNat]
  omega

/-- The word of a word's signed value is the word. -/
theorem wordOfInt_signedValue (x : Nat) : wordOfInt (signedValue 256 x) = .ofNat x := by
  rw [← wordOfInt_natCast, wordOfInt_eq_iff, signedValue_word]
  split <;> omega

/-- A word is that of an integer in the range of `int256` when the integer is its signed value. -/
theorem ofNat_eq_wordOfInt {x : Nat} (hx : x < 2 ^ 256) {i : Int} (hl : -2 ^ 255 ≤ i)
    (hu : i < 2 ^ 255) : UInt256.ofNat x = wordOfInt i ↔ signedValue 256 x = i := by
  have := signedValue_bounds hx
  rw [← wordOfInt_signedValue, wordOfInt_eq_iff]
  omega

theorem signedValue_eq_magnitude {x : Nat} (hx : x < 2 ^ 256) :
    signedValue 256 x = if 2 ^ 255 ≤ x then -(Ratsol.UInt256.magnitude x : Int)
      else Ratsol.UInt256.magnitude x := by
  rw [signedValue_word]
  unfold Ratsol.UInt256.magnitude
  split <;> split <;> omega

theorem magnitude_le {x : Nat} (hx : x < 2 ^ 256) : Ratsol.UInt256.magnitude x ≤ 2 ^ 255 := by
  unfold Ratsol.UInt256.magnitude
  split <;> omega

/-- The word of `-n`. -/
theorem wordOfInt_neg {n : Nat} (hn : n ≤ 2 ^ 256) : wordOfInt (-(n : Int)) = .ofNat (2 ^ 256 - n) := by
  rw [← wordOfInt_natCast, wordOfInt_eq_iff]
  omega

theorem mul_eq (x y : Nat) :
    (UInt256.ofNat x).mul (.ofNat y) = wordOfInt (signedValue 256 x * signedValue 256 y) := by
  have h : ∀ z : Nat, signedValue 256 z % 2 ^ 256 = (z : Int) % 2 ^ 256 := fun z => by
    rw [signedValue_word]; split <;> omega
  rw [Ratsol.UInt256.mul_ofNat, Ratsol.UInt256.ofNat_mod, ← wordOfInt_natCast, wordOfInt_eq_iff,
    Int.mul_emod, h, h, ← Int.mul_emod, Int.natCast_mul]

theorem sdiv_eq {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    (UInt256.ofNat x).sdiv (.ofNat y)
      = wordOfInt ((signedValue 256 x).tdiv (signedValue 256 y)) := by
  have hle : Ratsol.UInt256.magnitude x / Ratsol.UInt256.magnitude y ≤ 2 ^ 256 :=
    Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans (magnitude_le hx) (by decide))
  rw [Ratsol.UInt256.sdiv_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    signedValue_eq_magnitude hx, signedValue_eq_magnitude hy]
  by_cases h1 : 2 ^ 255 ≤ x <;> by_cases h2 : 2 ^ 255 ≤ y <;>
    simp only [h1, h2, ite_true, ite_false, iff_true, iff_false, not_true_eq_false,
      Int.neg_tdiv, Int.tdiv_neg, Int.neg_neg, ← Int.ofNat_tdiv, wordOfInt_natCast,
      wordOfInt_neg hle]

theorem smod_eq {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (h0 : y ≠ 0) :
    (UInt256.ofNat x).smod (.ofNat y)
      = wordOfInt ((signedValue 256 x).tmod (signedValue 256 y)) := by
  have hle : Ratsol.UInt256.magnitude x % Ratsol.UInt256.magnitude y ≤ 2 ^ 256 :=
    Nat.le_trans (Nat.mod_le _ _) (Nat.le_trans (magnitude_le hx) (by decide))
  rw [Ratsol.UInt256.smod_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, ite_eq_right h0,
    signedValue_eq_magnitude hx, signedValue_eq_magnitude hy]
  by_cases h1 : 2 ^ 255 ≤ x <;> by_cases h2 : 2 ^ 255 ≤ y <;>
    simp only [h1, h2, ite_true, ite_false,
      Int.neg_tmod, Int.tmod_neg, ← Int.ofNat_tmod, wordOfInt_natCast, wordOfInt_neg hle]

theorem mul_wordOfInt (i j : Int) : (wordOfInt i).mul (wordOfInt j) = wordOfInt (i * j) := by
  have h : ∀ k : Int, ((k % 2 ^ 256).toNat : Int) = k % 2 ^ 256 := fun k => by omega
  unfold wordOfInt
  rw [Ratsol.UInt256.mul_ofNat, Ratsol.UInt256.ofNat_mod, ← wordOfInt_natCast]
  change _ = wordOfInt (i * j)
  rw [wordOfInt_eq_iff, Int.natCast_mul, h, h, ← Int.mul_emod]

theorem sdiv_wordOfInt {i j : Int} (hi : -2 ^ 255 ≤ i) (hi' : i < 2 ^ 255) (hj : -2 ^ 255 ≤ j)
    (hj' : j < 2 ^ 255) : (wordOfInt i).sdiv (wordOfInt j) = wordOfInt (i.tdiv j) := by
  have h : ∀ k : Int, -2 ^ 255 ≤ k → k < 2 ^ 255 → signedValue 256 (k % 2 ^ 256).toNat = k :=
    fun k h1 h2 => by rw [signedValue_word]; split <;> omega
  conv => lhs; unfold wordOfInt
  rw [sdiv_eq (by omega) (by omega), h i hi hi', h j hj hj']

theorem signextend_eq {k : Nat} (hk : k ≤ 31) (x : Nat) :
    (UInt256.ofNat k).signextend (.ofNat x)
      = wordOfInt (signedValue (8 * (k + 1)) (x % 2 ^ (8 * (k + 1)))) := by
  rw [Ratsol.UInt256.signextend_ofNat, Nat.mod_eq_of_lt (a := k) (by omega), ite_eq_right (by omega)]
  have hw : 8 * (k + 1) - 1 = 8 * k + 7 := by omega
  have hle : 2 ^ (8 * (k + 1)) ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt := Nat.mod_lt x (Nat.two_pow_pos (8 * (k + 1)))
  unfold signedValue
  rw [hw]
  generalize x % 2 ^ (8 * (k + 1)) = y at hlt ⊢
  split
  · rw [wordOfInt_natCast]
  · have : (y : Int) - 2 ^ (8 * (k + 1)) = -((2 ^ (8 * (k + 1)) - y : Nat) : Int) := by
      push_cast [Nat.le_of_lt hlt]; omega
    rw [this, wordOfInt_neg (by omega)]
    exact congrArg UInt256.ofNat (by omega)

/-- `eq(a, b)` for any two words. -/
theorem eq_eq_ite (a b : UInt256) : a.eq b = if a = b then .ofNat 1 else .ofNat 0 := by
  rw [← Ratsol.UInt256.ofNat_toNat a, ← Ratsol.UInt256.ofNat_toNat b, Ratsol.UInt256.eq_ofNat]
  exact if_congr (Ratsol.UInt256.ofNat_eq_ofNat _ _).symm rfl rfl

/-- `solc`'s check of a signed product: with `p` the product modulo `2 ^ 256`, the exact product fits
in an `int256` when `x` is zero or `sdiv(p, x)` gives `y` back, except when `x` is negative and `y` is
`-2 ^ 255` (for `x = -1`, `sdiv` overflows too and gives `y` back). -/
theorem mul_fits_iff {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    (¬(2 ^ 255 ≤ x ∧ y = 2 ^ 255) ∧
      (x = 0 ∨ UInt256.ofNat y = ((UInt256.ofNat x).mul (.ofNat y)).sdiv (.ofNat x)))
      ↔ -2 ^ 255 ≤ signedValue 256 x * signedValue 256 y ∧
        signedValue 256 x * signedValue 256 y < 2 ^ 255 := by
  have hmul := mul_eq x y
  rw [Ratsol.UInt256.mul_ofNat] at hmul ⊢
  have hp : x * y % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (by decide)
  rw [sdiv_eq hp hx]
  generalize x * y % 2 ^ 256 = p at hmul hp ⊢
  rw [← wordOfInt_signedValue p, wordOfInt_eq_iff] at hmul
  have hX := signedValue_bounds hx
  have hY := signedValue_bounds hy
  have hP := signedValue_bounds hp
  have hx0 : x = 0 ↔ signedValue 256 x = 0 := by rw [signedValue_word]; split <;> omega
  have hxn : 2 ^ 255 ≤ x ↔ signedValue 256 x < 0 := by rw [signedValue_word]; split <;> omega
  have hym : y = 2 ^ 255 ↔ signedValue 256 y = -2 ^ 255 := by rw [signedValue_word]; split <;> omega
  rw [← wordOfInt_signedValue y, wordOfInt_eq_iff, hx0, hxn, hym]
  generalize signedValue 256 x = X at *
  generalize signedValue 256 y = Y at *
  generalize signedValue 256 p = P at *
  by_cases hX0 : X = 0
  · subst hX0; simp
  have hdm := Int.mul_tdiv_add_tmod P X
  have hr : (P.tmod X).natAbs < X.natAbs := by
    rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by omega)
  constructor
  · rintro ⟨hn, h | h⟩
    · exact absurd h hX0
    · -- the quotient is `Y`: the remainder is a multiple of `2 ^ 256` smaller than `X`
      have hq : (P.tdiv X).natAbs ≤ P.natAbs := by
        rw [Int.natAbs_tdiv]; exact Nat.div_le_self _ _
      have hYq : Y = P.tdiv X := by
        by_cases hov : P.tdiv X = 2 ^ 255
        · rw [hov] at hdm h
          exact absurd ⟨by omega, by omega⟩ hn
        · omega
      rw [← hYq] at hdm
      have : P.tmod X = 0 := by omega
      omega
  · intro hfit
    have hPeq : P = X * Y := by omega
    refine ⟨?_, .inr ?_⟩
    · rintro ⟨hneg, rfl⟩
      have : 2 ^ 255 ≤ X * -2 ^ 255 := by omega
      omega
    · rw [hPeq, Int.mul_tdiv_cancel_left _ hX0]

end Ratsol.Math
