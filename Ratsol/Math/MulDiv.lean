import EvmYul.UInt256

/-!
# `⌊x * y / d⌋` with a 512-bit product, on numbers

OpenZeppelin's `Math.mulDiv` (after Remco Bloemen and Uniswap) computes `⌊x * y / d⌋` for 256-bit
words although `x * y` can need 512 bits. This module proves, on natural numbers, why each step of
it is right; `Ratsol.Yul.MulDiv` connects the steps to the Yul `solc` emits. With `B = 2 ^ 256`:

1. `high_eq`: the high word `x * y / B` of the product comes from its residues modulo `B` and
   `B - 1` (`mul` and `mulmod(x, y, not(0))`).
2. `div_lt_iff`: the result fits in a word exactly when the high word is below `d`.
3. `land_neg`: `d & -d` is the largest power of two `2 ^ k` that divides `d = 2 ^ k * o`, `o` odd.
4. `shift_in`: dividing the exact 512-bit number `high * B + low` by `2 ^ k` modulo `B`, from its
   two words.
5. `seed_inverse` and `newton`: `(3 * o) xor 2` is an inverse of `o` modulo `2 ^ 4`, and each step
   `i * (2 - o * i)` doubles the number of correct bits, so six steps give an inverse modulo `B`.
6. `exact_div`: an exact quotient below `B` is the product with that inverse modulo `B`.
-/

namespace Ratsol.Math

/-- `x * y` modulo `2 ^ 256 - 1` is the sum of its high and low words, reduced once. So the high word
is that residue minus the low word, and one less when the subtraction borrows. -/
theorem high_eq {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    x * y % (2 ^ 256 - 1)
      = if x * y / 2 ^ 256 + x * y % 2 ^ 256 < 2 ^ 256 - 1 then x * y / 2 ^ 256 + x * y % 2 ^ 256
        else x * y / 2 ^ 256 + x * y % 2 ^ 256 - (2 ^ 256 - 1) := by
  have hle : x * y ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) := Nat.mul_le_mul (by omega) (by omega)
  generalize x * y = p at *
  have h1 : p % (2 ^ 256 - 1) = (p / 2 ^ 256 + p % 2 ^ 256) % (2 ^ 256 - 1) := by omega
  rw [h1]
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · omega

/-- The quotient fits in a word exactly when the high word of the product is below the divisor. -/
theorem div_lt_iff {p d : Nat} (hd : 0 < d) : p / d < 2 ^ 256 ↔ p / 2 ^ 256 < d := by
  rw [Nat.div_lt_iff_lt_mul hd, Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]

/-- A number below `2 ^ n` has no bit in common with its complement in `n` bits. -/
theorem land_compl (m n : Nat) (h : m < 2 ^ n) : m &&& (2 ^ n - (m + 1)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_succ h, Nat.zero_testBit]
  cases m.testBit i <;> simp

/-- Every positive number is a power of two times an odd number. -/
theorem exists_two_pow_mul_odd {d : Nat} (h : 0 < d) : ∃ k m, d = 2 ^ k * (2 * m + 1) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.mod_two_eq_zero_or_one d with h2 | h2
    · obtain ⟨k, m, hk⟩ := ih (d / 2) (by omega) (by omega)
      exact ⟨k + 1, m, by rw [Nat.pow_succ', Nat.mul_assoc, ← hk]; omega⟩
    · exact ⟨0, d / 2, by omega⟩

/-- `d & -d` is the largest power of two that divides `d`. -/
theorem land_neg {k m : Nat} (h : 2 ^ k * (2 * m + 1) < 2 ^ 256) :
    (2 ^ k * (2 * m + 1)) &&& (2 ^ 256 - 2 ^ k * (2 * m + 1)) = 2 ^ k := by
  have hk : k < 256 := by
    by_contra hk
    have : 2 ^ 256 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ k * 1 ≤ 2 ^ k * (2 * m + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨n, hn⟩ : ∃ n, 256 = k + (n + 1) := ⟨255 - k, by omega⟩
  have hB : (2 : Nat) ^ 256 = 2 ^ k * (2 * 2 ^ n) := by rw [hn, Nat.pow_add, Nat.pow_succ']
  rw [hB] at h ⊢
  have hm : 2 * m + 1 < 2 * 2 ^ n := Nat.lt_of_mul_lt_mul_left h
  have e : 2 * 2 ^ n - (2 * m + 1) = 2 * (2 ^ n - (m + 1)) + 1 := by omega
  rw [← Nat.mul_sub, e, Nat.mul_comm (2 ^ k), Nat.mul_comm (2 ^ k), ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_eq, ← Nat.shiftLeft_and_distrib]
  have e2 : (2 * m + 1) &&& (2 * (2 ^ n - (m + 1)) + 1) = 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp
    | succ i =>
      have := congrArg (·.testBit i) (land_compl m n (by omega))
      simp only [Nat.testBit_and, Nat.zero_testBit] at this
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
        show (2 * m + 1) / 2 = m by omega,
        show (2 * (2 ^ n - (m + 1)) + 1) / 2 = 2 ^ n - (m + 1) by omega, this]
      simp
  rw [e2, Nat.shiftLeft_eq, Nat.one_mul]

/-- `-2 ^ k / 2 ^ k + 1` is `2 ^ (256 - k)`, before it wraps (at `k = 0`). -/
theorem flip_twos {k : Nat} (hk : k < 256) : (2 ^ 256 - 2 ^ k) / 2 ^ k + 1 = 2 ^ (256 - k) := by
  have hB : (2 : Nat) ^ 256 = 2 ^ k * 2 ^ (256 - k) := by rw [← Nat.pow_add]; congr 1; omega
  have hp : 0 < 2 ^ (256 - k) := Nat.two_pow_pos _
  rw [hB, show 2 ^ k * 2 ^ (256 - k) - 2 ^ k = 2 ^ k * (2 ^ (256 - k) - 1) by
    rw [Nat.mul_sub, Nat.mul_one], Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
  omega

/-- The 512-bit number `h * 2 ^ 256 + l` divided by `2 ^ k`, modulo `2 ^ 256`: the low word shifted
right, with the low bits of the high word shifted in above it. -/
theorem shift_in {k h l : Nat} (hk : k < 256) (hl : l < 2 ^ 256) :
    (l / 2 ^ k) ||| (h * (2 ^ (256 - k) % 2 ^ 256) % 2 ^ 256)
      = (h * 2 ^ 256 + l) / 2 ^ k % 2 ^ 256 := by
  have hB : (2 : Nat) ^ 256 = 2 ^ (256 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have hlt : l / 2 ^ k < 2 ^ (256 - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← hB]; exact hl
  have e1 : h * (2 ^ (256 - k) % 2 ^ 256) % 2 ^ 256 = 2 ^ (256 - k) * (h % 2 ^ k) := by
    rw [Nat.mul_mod_mod, Nat.mul_comm h]
    conv => lhs; rw [hB]
    exact Nat.mul_mod_mul_left _ _ _
  have e2 : (h * 2 ^ 256 + l) / 2 ^ k = 2 ^ (256 - k) * h + l / 2 ^ k := by
    have : h * 2 ^ 256 + l = l + 2 ^ k * (2 ^ (256 - k) * h) := by
      conv => lhs; rw [hB]
      ring
    rw [this, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.add_comm]
  have e3 : (2 ^ (256 - k) * h + l / 2 ^ k) % 2 ^ 256 = 2 ^ (256 - k) * (h % 2 ^ k) + l / 2 ^ k := by
    have hh := Nat.div_add_mod h (2 ^ k)
    have hb : 2 ^ (256 - k) * (h % 2 ^ k) + l / 2 ^ k < 2 ^ 256 := by
      have : 2 ^ (256 - k) * (h % 2 ^ k + 1) ≤ 2 ^ (256 - k) * 2 ^ k :=
        Nat.mul_le_mul_left _ (Nat.mod_lt _ (Nat.two_pow_pos k))
      rw [← hB, Nat.mul_add, Nat.mul_one] at this
      omega
    have : 2 ^ (256 - k) * h + l / 2 ^ k
        = 2 ^ (256 - k) * (h % 2 ^ k) + l / 2 ^ k + 2 ^ 256 * (h / 2 ^ k) := by
      conv => lhs; rw [← hh]
      conv => rhs; rw [hB]
      ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  rw [e1, e2, e3, Nat.or_comm, Nat.two_pow_add_eq_or_of_lt hlt]

/-- `(3 * o) xor 2` is an inverse of an odd `o` modulo `2 ^ 4`. -/
theorem seed_inverse {o : Nat} (ho : o % 2 = 1) :
    o * ((3 * o % 2 ^ 256) ^^^ 2) % 2 ^ 4 = 1 := by
  have h : ((3 * o % 2 ^ 256) ^^^ 2) % 2 ^ 4 = (3 * (o % 2 ^ 4) % 2 ^ 4) ^^^ 2 := by
    rw [Nat.xor_mod_two_pow, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 4 ∣ 2 ^ 256)]
    congr 1
    omega
  rw [Nat.mul_mod, h]
  have hr : o % 2 ^ 4 < 16 := Nat.mod_lt _ (by decide)
  have hr2 : o % 2 ^ 4 % 2 = 1 := by omega
  generalize o % 2 ^ 4 = r at hr hr2
  revert r
  decide

/-- One step of the word iteration `i * (2 - o * i)`, with every operation modulo `2 ^ 256`. -/
def newtonStep (o i : Nat) : Nat := i * ((2 + (2 ^ 256 - o * i % 2 ^ 256)) % 2 ^ 256) % 2 ^ 256

/-- A step doubles the number of correct bits of an inverse. -/
theorem newton {o i n : Nat} (hn : 2 * n ≤ 256) (h : o * i % 2 ^ n = 1 % 2 ^ n) :
    o * newtonStep o i % 2 ^ (2 * n) = 1 % 2 ^ (2 * n) := by
  obtain ⟨t, ht⟩ : ∃ t : Int, (newtonStep o i : Int) = i * (2 - o * i) + 2 ^ 256 * t := by
    have ha : o * i % 2 ^ 256 ≤ 2 ^ 256 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
    have h1 := Nat.div_add_mod (o * i) (2 ^ 256)
    have h2 := Nat.div_add_mod (2 + (2 ^ 256 - o * i % 2 ^ 256)) (2 ^ 256)
    have h3 := Nat.div_add_mod (i * ((2 + (2 ^ 256 - o * i % 2 ^ 256)) % 2 ^ 256)) (2 ^ 256)
    change _ + newtonStep o i = _ at h3
    generalize (2 + (2 ^ 256 - o * i % 2 ^ 256)) % 2 ^ 256 = s at h2 h3
    generalize (2 + (2 ^ 256 - o * i % 2 ^ 256)) / 2 ^ 256 = q2 at h2
    generalize i * s / 2 ^ 256 = q3 at h3
    generalize o * i % 2 ^ 256 = a at ha h1 h2
    generalize hq : o * i / 2 ^ 256 = q1 at h1
    refine ⟨i * q1 + i - i * q2 - q3, ?_⟩
    zify [ha] at h1 h2 h3
    rw [eq_sub_of_add_eq' h3, eq_sub_of_add_eq' h2, eq_sub_of_add_eq' h1]
    ring
  obtain ⟨c, hc⟩ : ∃ c : Int, 1 - (o : Int) * i = 2 ^ n * c := by
    have : ((2 ^ n : Nat) : Int) ∣ 1 - ((o * i : Nat) : Int) := by
      apply Int.dvd_of_emod_eq_zero
      rw [Int.sub_emod, ← Int.natCast_emod, h, ← Nat.cast_one, ← Int.natCast_emod, sub_self,
        Int.zero_emod]
    obtain ⟨c, hc⟩ := this
    exact ⟨c, by push_cast at hc; exact hc⟩
  have hB : (2 : Int) ^ 256 = 2 ^ (2 * n) * 2 ^ (256 - 2 * n) := by
    rw [← pow_add]; congr 1; omega
  have h3 : (1 : Int) - ((o * newtonStep o i : Nat) : Int)
      = ((2 ^ (2 * n) : Nat) : Int) * (c * c - 2 ^ (256 - 2 * n) * (o * t)) := by
    have hsq : (1 : Int) - o * (i * (2 - o * i)) = (1 - o * i) * (1 - o * i) := by ring
    have hp : (2 : Int) ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
    push_cast
    rw [ht, mul_add, ← sub_sub, hsq, hc, hB, hp]
    ring
  have h4 : ((o * newtonStep o i : Nat) : Int) % ((2 ^ (2 * n) : Nat) : Int)
      = ((1 : Nat) : Int) % ((2 ^ (2 * n) : Nat) : Int) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd
      ((dvd_sub_comm).1 ⟨_, h3⟩))
  exact_mod_cast h4

/-- The word inverse `mulDiv` computes: the seed, then six steps. -/
def inverse (o : Nat) : Nat :=
  newtonStep o (newtonStep o (newtonStep o (newtonStep o (newtonStep o (newtonStep o
    ((3 * o % 2 ^ 256) ^^^ 2))))))

/-- `inverse o` is the inverse of an odd `o` modulo `2 ^ 256`. -/
theorem inverse_eq {o : Nat} (ho : o % 2 = 1) : o * inverse o % 2 ^ 256 = 1 :=
  newton (n := 128) (by decide) <| newton (n := 64) (by decide) <| newton (n := 32) (by decide) <|
    newton (n := 16) (by decide) <| newton (n := 8) (by decide) <| newton (n := 4) (by decide) <|
    seed_inverse ho

/-- An exact quotient `q = q * o / o` below `2 ^ 256`, as the product with the inverse of `o`. -/
theorem exact_div {q o i : Nat} (hq : q < 2 ^ 256) (hi : o * i % 2 ^ 256 = 1) :
    q * o % 2 ^ 256 * i % 2 ^ 256 = q := by
  rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod, hi, Nat.mul_one, Nat.mod_mod,
    Nat.mod_eq_of_lt hq]

end Ratsol.Math
