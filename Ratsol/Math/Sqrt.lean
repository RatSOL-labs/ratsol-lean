import Batteries.Data.Nat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `⌊√a⌋` by six Newton steps, on numbers

OpenZeppelin's `Math.sqrt` computes `⌊√a⌋` for a 256-bit word without a loop. This module proves on
natural numbers that its result is `Nat.sqrt a` (`sqrtNewton_eq`); `Ratsol.Yul.Sqrt` connects it to
the Yul `solc` emits. With `r = Nat.sqrt a`:

1. `seed_spec`: seven comparisons find the power of two `s` with `s ≤ √a < 2 * s`.
2. The first estimate is `3 * s / 2`, the middle of that interval, at most `s / 2` away from `r`.
3. `le_newton`: a step `(x + a / x) / 2` never gives less than `r`.
4. `newton_le`: from an estimate at distance `d` of `r`, it gives at most `r + 1 + d² / (2 * s)`.
   The extra 1 is what rounding can cost.
5. `error_le`: so after six steps the estimate is `r` or `r + 1`. The bound depends on `s` only, a
   power of two below `2 ^ 128`, and is computed for each of them.
6. `sqrt_of_close`: comparing the estimate with `a` divided by it tells the two apart.
-/

namespace Ratsol.Math

/-! ## The algorithm -/

/-- One comparison of the search for the seed, on the rest `p.1` of `a` and the power of two `p.2`
found so far: a rest of `2 ^ (2 * m)` or more is divided by it, for a factor `2 ^ m` in the root. -/
def seedStep (m : Nat) (p : Nat × Nat) : Nat × Nat :=
  if p.1 < 2 ^ (2 * m) then p else (p.1 / 2 ^ (2 * m), p.2 * 2 ^ m)

/-- The largest power of two that is at most `√a`, for `0 < a < 2 ^ 256`. -/
def seed (a : Nat) : Nat :=
  (seedStep 1 (seedStep 2 (seedStep 4 (seedStep 8 (seedStep 16 (seedStep 32
    (seedStep 64 (a, 1)))))))).2

/-- A step of Newton's method for the root of `a`. -/
def sqrtStep (a x : Nat) : Nat := (x + a / x) / 2

/-- The estimate after six steps from `x`. -/
def sqrtSteps (a x : Nat) : Nat :=
  sqrtStep a (sqrtStep a (sqrtStep a (sqrtStep a (sqrtStep a (sqrtStep a x)))))

/-- `⌊√a⌋` as OpenZeppelin computes it, for `a` above 1: the estimate, less one if it is too
large. -/
def sqrtNewton (a : Nat) : Nat :=
  let x := sqrtSteps a (3 * seed a / 2)
  x - if a / x < x then 1 else 0

/-! ## The seed -/

/-- What the search keeps: `p.1` is `a` divided by the square of the power of two `p.2`, and is
positive and below `2 ^ n`. -/
def SeedInv (a n : Nat) (p : Nat × Nat) : Prop :=
  (∃ k, p.2 = 2 ^ k) ∧ p.2 * p.2 * p.1 ≤ a ∧ a < p.2 * p.2 * (p.1 + 1) ∧ 0 < p.1 ∧ p.1 < 2 ^ n

theorem SeedInv.step {a m : Nat} {p : Nat × Nat} (h : SeedInv a (2 * (2 * m)) p) :
    SeedInv a (2 * m) (seedStep m p) := by
  obtain ⟨⟨k, hk⟩, hle, hlt, hpos, hn⟩ := h
  unfold seedStep
  split
  · exact ⟨⟨k, hk⟩, hle, hlt, hpos, ‹_›⟩
  · rename_i hge
    have hb : 0 < 2 ^ (2 * m) := Nat.two_pow_pos _
    have hsq : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by rw [← Nat.pow_add, Nat.two_mul]
    have hs : p.2 * 2 ^ m * (p.2 * 2 ^ m) = p.2 * p.2 * 2 ^ (2 * m) := by rw [← hsq]; ring
    refine ⟨⟨k + m, by simp only [hk, Nat.pow_add]⟩, ?_, ?_, Nat.div_pos (by omega) hb, ?_⟩
    · simp only [hs, Nat.mul_assoc]
      rw [← Nat.mul_assoc p.2]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)) hle
    · simp only [hs, Nat.mul_assoc]
      rw [← Nat.mul_assoc p.2]
      refine Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left _ ?_)
      exact Nat.lt_mul_div_succ _ hb
    · refine Nat.div_lt_of_lt_mul ?_
      rw [← Nat.pow_add, ← Nat.two_mul]
      exact hn

/-- The seed is the power of two `s` with `s ≤ √a < 2 * s`. -/
theorem seed_spec {a : Nat} (h0 : 0 < a) (ha : a < 2 ^ 256) :
    ∃ k < 128, seed a = 2 ^ k ∧ seed a * seed a ≤ a ∧ a < 4 * (seed a * seed a) := by
  have h : SeedInv a (2 * (2 * 64)) (a, 1) :=
    ⟨⟨0, rfl⟩, by simp, by simp, h0, ha⟩
  obtain ⟨⟨k, hk⟩, hle, hlt, hpos, hn⟩ := SeedInv.step (m := 1) <| SeedInv.step (m := 2) <|
    SeedInv.step (m := 4) <| SeedInv.step (m := 8) <| SeedInv.step (m := 16) <|
    SeedInv.step (m := 32) h.step
  rw [← seed] at hk hle hlt
  have hsq : seed a * seed a ≤ a := Nat.le_trans (Nat.le_mul_of_pos_right _ hpos) hle
  refine ⟨k, ?_, hk, hsq, Nat.lt_of_lt_of_le hlt ?_⟩
  · rw [hk, ← Nat.pow_add] at hsq
    have := (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt hsq ha)
    omega
  · rw [Nat.mul_comm 4]
    exact Nat.mul_le_mul_left _ hn

/-! ## The steps -/

/-- A step never goes below the root. -/
theorem le_newton {a r x : Nat} (hr : r * r ≤ a) (hx : 0 < x) : r ≤ sqrtStep a x := by
  have h : 2 * r - x ≤ a / x := by
    rw [Nat.le_div_iff_mul_le hx]
    refine Nat.le_trans ?_ hr
    rcases Nat.le_total x (2 * r) with h | h
    · zify [h]
      nlinarith [sq_nonneg ((r : Int) - x)]
    · simp [Nat.sub_eq_zero_of_le h]
  unfold sqrtStep
  omega

/-- From an estimate `x` at distance `e` of the root `r`, a step exceeds `r + 1` by at most
`(e² + 2 * (r - x)) / (2 * x)`. -/
theorem newton_excess {a r x t : Nat} {e : Int} (hr : a < (r + 1) * (r + 1))
    (he : (x : Int) - r = e) (ht : sqrtStep a x = r + 1 + t) :
    2 * (x : Int) * t ≤ e * e + 2 * (r - x) := by
  have h1 : 2 * (r + 1 + t) ≤ x + a / x := ht ▸ Nat.mul_div_le _ _
  have h2 : x * (a / x) ≤ a := Nat.mul_div_le _ _
  zify at h1 h2 hr
  subst he
  nlinarith [mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg x)]

/-- A step from an estimate `x` at most `d` above the root `r`, which is at least `s`. -/
theorem newton_le {a r x s d : Nat} (hr : a < (r + 1) * (r + 1)) (hs : 0 < s) (hsr : s ≤ r)
    (hrx : r ≤ x) (hx : x ≤ r + d) : sqrtStep a x ≤ r + (1 + d * d / (2 * s)) := by
  rcases Nat.lt_or_ge (sqrtStep a x) (r + 1) with hc | hc
  · exact Nat.le_trans (Nat.le_of_lt_succ hc) (Nat.le_add_right _ _)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hrx
  have h := newton_excess (e := e) hr (by omega) ht
  have h4 : t * (2 * s) ≤ 2 * (r + e) * t := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  have he : e * e ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
  have : t ≤ d * d / (2 * s) := by
    refine (Nat.le_div_iff_mul_le (by omega)).2 ?_
    push_cast at h
    zify at *
    linarith
  omega

/-- The distance bound after the first step, from `3 * s / 2`. -/
def firstError (s : Nat) : Nat := 1 + (s / 2 * (s / 2) + 2 * (s / 2)) / (2 * (3 * s / 2))

/-- The distance bound after a step from a distance of at most `d`. -/
def nextError (s d : Nat) : Nat := 1 + d * d / (2 * s)

/-- For every seed, six steps leave a distance of at most 1. -/
theorem error_le : ∀ k < 128, nextError (2 ^ k) (nextError (2 ^ k) (nextError (2 ^ k)
    (nextError (2 ^ k) (nextError (2 ^ k) (firstError (2 ^ k)))))) ≤ 1 := by
  decide +kernel

/-- The first step, from `3 * s / 2`. -/
theorem first_le {a r s : Nat} (hr : a < (r + 1) * (r + 1)) (hsr : s ≤ r) (hrs : r < 2 * s) :
    sqrtStep a (3 * s / 2) ≤ r + firstError s := by
  rcases Nat.lt_or_ge (sqrtStep a (3 * s / 2)) (r + 1) with hc | hc
  · exact Nat.le_trans (Nat.le_of_lt_succ hc) (Nat.le_add_right _ _)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hc
  have h := newton_excess hr rfl ht
  have he : ((3 * s / 2 : Nat) - (r : Int)) * ((3 * s / 2 : Nat) - r) ≤ (s / 2 * (s / 2) : Nat) := by
    have h1 : ((3 * s / 2 : Nat) : Int) - r ≤ (s / 2 : Nat) := by omega
    have h2 : -((s / 2 : Nat) : Int) ≤ (3 * s / 2 : Nat) - r := by omega
    rw [Int.natCast_mul]
    generalize ((3 * s / 2 : Nat) : Int) - r = e at *
    generalize ((s / 2 : Nat) : Int) = y at *
    nlinarith
  have : t ≤ (s / 2 * (s / 2) + 2 * (s / 2)) / (2 * (3 * s / 2)) := by
    refine (Nat.le_div_iff_mul_le (by omega)).2 ?_
    rw [Nat.mul_comm]
    have h3 : (r : Int) - (3 * s / 2 : Nat) ≤ (s / 2 : Nat) := by omega
    zify at *
    linarith
  unfold firstError
  omega

/-- The estimate after six steps is the root or one more. -/
theorem sqrtSteps_spec {a : Nat} (h0 : 0 < a) (ha : a < 2 ^ 256) :
    a.sqrt ≤ sqrtSteps a (3 * seed a / 2) ∧ sqrtSteps a (3 * seed a / 2) ≤ a.sqrt + 1 := by
  obtain ⟨k, hk, hseed, hle, hlt⟩ := seed_spec h0 ha
  have hr1 := Nat.sqrt_le a
  have hr2 := Nat.lt_succ_sqrt a
  have hpos : 0 < seed a := by rw [hseed]; exact Nat.two_pow_pos k
  have hsr : seed a ≤ a.sqrt := Nat.le_sqrt.2 hle
  have hrs : a.sqrt < 2 * seed a := by
    by_contra hc
    have := Nat.mul_le_mul (Nat.le_of_not_lt hc) (Nat.le_of_not_lt hc)
    have e : 2 * seed a * (2 * seed a) = 4 * (seed a * seed a) := by ring
    omega
  have herr := error_le k hk
  rw [← hseed] at herr
  unfold sqrtSteps
  generalize seed a = s at *
  have l1 := le_newton hr1 (by omega : 0 < 3 * s / 2)
  have u1 := first_le hr2 hsr hrs
  have l2 := le_newton hr1 (by omega : 0 < sqrtStep a (3 * s / 2))
  have u2 := newton_le hr2 hpos hsr l1 u1
  have l3 := le_newton hr1 (Nat.lt_of_lt_of_le (by omega : 0 < a.sqrt) l2)
  have u3 := newton_le hr2 hpos hsr l2 u2
  have l4 := le_newton hr1 (Nat.lt_of_lt_of_le (by omega : 0 < a.sqrt) l3)
  have u4 := newton_le hr2 hpos hsr l3 u3
  have l5 := le_newton hr1 (Nat.lt_of_lt_of_le (by omega : 0 < a.sqrt) l4)
  have u5 := newton_le hr2 hpos hsr l4 u4
  have l6 := le_newton hr1 (Nat.lt_of_lt_of_le (by omega : 0 < a.sqrt) l5)
  have u6 := newton_le hr2 hpos hsr l5 u5
  exact ⟨l6, Nat.le_trans u6 (Nat.add_le_add_left herr _)⟩

/-- An estimate that is the root or one more is too large exactly when it exceeds `a` divided by
it. -/
theorem sqrt_of_close {a x : Nat} (hx : 0 < x) (h1 : a.sqrt ≤ x) (h2 : x ≤ a.sqrt + 1) :
    (x - if a / x < x then 1 else 0) = a.sqrt := by
  have hr1 := Nat.sqrt_le a
  have hr2 := Nat.lt_succ_sqrt a
  rcases Nat.lt_or_eq_of_le h1 with h | h
  · obtain rfl : x = a.sqrt + 1 := by omega
    rw [ite_eq_left (Nat.div_lt_of_lt_mul hr2)]
    rfl
  · rw [← h] at hx ⊢
    rw [ite_eq_right (Nat.not_lt.2 ((Nat.le_div_iff_mul_le hx).2 hr1))]
    rfl

/-- The code's result is `⌊√a⌋`. -/
theorem sqrtNewton_eq {a : Nat} (h0 : 0 < a) (ha : a < 2 ^ 256) : sqrtNewton a = a.sqrt := by
  obtain ⟨h1, h2⟩ := sqrtSteps_spec h0 ha
  have : 0 < a.sqrt := Nat.le_sqrt.2 h0
  exact sqrt_of_close (by omega) h1 h2

end Ratsol.Math
