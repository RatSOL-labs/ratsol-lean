import Mathlib.Data.Nat.Log

/-!
# The logarithm to base 2 by binary search, on natural numbers

`⌊log₂ a⌋` of a number below `2 ^ 256` has eight bits. OpenZeppelin's `Math.log2` finds them from the
highest: with the bits above bit `k` known to be those of `t` (`logTop a (k + 1) = t`), bit `k` is
set exactly when `a / 2 ^ t` is at least `2 ^ 2 ^ k` (`logTop_step`). The last two bits are the
logarithm of `a / 2 ^ t`, which is then below 16, read from a table (`logTop_last`).

As in Lean and in OpenZeppelin, the logarithm of 0 is 0.
-/

namespace Ratsol.Math

/-- The logarithm of `a`, below `2 ^ 256`, with its lowest `k` bits cleared. The remainder by 256
    changes nothing for such an `a`, and makes `logTop_lt` true for every number. -/
def logTop (a k : Nat) : Nat := a.log2 % 256 / 2 ^ k * 2 ^ k

theorem logTop_lt (a k : Nat) : logTop a k < 256 :=
  Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) (Nat.mod_lt _ (by decide))

theorem log2_lt_256 {a : Nat} (ha : a < 2 ^ 256) : a.log2 < 256 := by
  rcases Nat.eq_zero_or_pos a with rfl | h
  · simp
  · exact (Nat.log2_lt (by omega)).2 ha

/-- Whether `a` still has `m` bits above its lowest `t`. -/
theorem le_div_pow {a t m : Nat} (hm : 0 < m) : 2 ^ m ≤ a / 2 ^ t ↔ t + m ≤ a.log2 := by
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos t), ← Nat.pow_add, Nat.add_comm m t]
  rcases Nat.eq_zero_or_pos a with rfl | h
  · simp only [Nat.log2_zero, Nat.le_zero, Nat.pow_eq_zero]; omega
  · exact (Nat.le_log2 (by omega)).symm

/-- The first bit, bit 7. -/
theorem logTop_first {a : Nat} (ha : a < 2 ^ 256) :
    (if 2 ^ 128 ≤ a then 2 ^ 7 else 0) = logTop a 7 := by
  have hl := log2_lt_256 ha
  have h := le_div_pow (a := a) (t := 0) (m := 128) (by decide)
  rw [Nat.pow_zero, Nat.div_one, Nat.zero_add] at h
  simp only [h, logTop, Nat.mod_eq_of_lt hl]
  split <;> omega

/-- The next bit, bit `k`. -/
theorem logTop_step {a k : Nat} (hk : k < 7) (ha : a < 2 ^ 256) :
    logTop a (k + 1) ||| (if 2 ^ 2 ^ k ≤ a / 2 ^ logTop a (k + 1) then 2 ^ k else 0)
      = logTop a k := by
  have hl := log2_lt_256 ha
  have table : ∀ k < 7, ∀ l < 256, (l / 2 ^ (k + 1) * 2 ^ (k + 1)
      ||| if l / 2 ^ (k + 1) * 2 ^ (k + 1) + 2 ^ k ≤ l then 2 ^ k else 0) = l / 2 ^ k * 2 ^ k := by
    decide +kernel
  simp only [le_div_pow (Nat.two_pow_pos k), logTop, Nat.mod_eq_of_lt hl]
  exact table k hk _ hl

/-- What is left for the last two bits. -/
theorem div_logTop_lt {a : Nat} (ha : a < 2 ^ 256) : a / 2 ^ logTop a 2 < 16 := by
  have hl := log2_lt_256 ha
  have h := le_div_pow (a := a) (t := logTop a 2) (m := 4) (by decide)
  have ht : ¬logTop a 2 + 4 ≤ a.log2 := by
    simp only [logTop, Nat.mod_eq_of_lt hl]; omega
  exact Nat.lt_of_not_le fun h' => ht (h.1 h')

/-- The last two bits. -/
theorem logTop_last {a : Nat} (ha : a < 2 ^ 256) :
    logTop a 2 ||| (a / 2 ^ logTop a 2).log2 = a.log2 := by
  have hl := log2_lt_256 ha
  have table : ∀ l < 256, (l / 2 ^ 2 * 2 ^ 2 ||| (l - l / 2 ^ 2 * 2 ^ 2)) = l := by decide +kernel
  have h : (a / 2 ^ logTop a 2).log2 = a.log2 - logTop a 2 := by
    simp only [Nat.log2_eq_log_two, Nat.log_div_base_pow]
  rw [h]
  simp only [logTop, Nat.mod_eq_of_lt hl]
  exact table _ hl

end Ratsol.Math
