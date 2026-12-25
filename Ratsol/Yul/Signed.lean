import Ratsol.Yul.UInt256

/-!
# Signed operations on literals, for `simp`

The EVM reads a word as a signed number in two's complement: a word `x` below `2 ^ 255` is `x`, and
any other word is `x - 2 ^ 256`. These lemmas do for `sgt`, `signextend`, `sar`, `sdiv` and `smod`
what `Ratsol.Yul.UInt256` does for the unsigned operations: they rewrite each one on
`UInt256.ofNat` arguments into `Nat` arithmetic that `simp` evaluates when the arguments are
numerals. (`slt` is there too, as `slt_ofNat`: `solc` uses it to check the size of the calldata of
every function.)

When the byte index of `signextend` or the shift of `sar` is a numeral and the word is symbolic, what
is left is a condition on the sign bit and linear arithmetic with literal powers of two, which
`omega` can read.
-/

namespace Ratsol.UInt256

open EvmYul

theorem toNat_eq (a : UInt256) : a.toNat = a.val.val := rfl

/-- `sgt(a, b)` is `slt(b, a)`. -/
theorem sgt_eq_slt (a b : UInt256) : a.sgt b = b.slt a := by
  unfold UInt256.sgt UInt256.slt UInt256.sgtBool UInt256.sltBool
  by_cases ha : a.toNat ≥ 2 ^ 255 <;> by_cases hb : b.toNat ≥ 2 ^ 255 <;>
    simp only [ha, hb, ite_true, ite_false, gt_iff_lt]

/-- Signed greater-than, in the form of `slt_ofNat` with the operands exchanged. -/
@[simp] theorem sgt_ofNat (a b : Nat) :
    (UInt256.ofNat a).sgt (UInt256.ofNat b)
      = if (if 2 ^ 255 ≤ b % 2 ^ 256 then (2 ^ 255 ≤ a % 2 ^ 256 → b % 2 ^ 256 < a % 2 ^ 256)
            else (a % 2 ^ 256 < 2 ^ 255 ∧ b % 2 ^ 256 < a % 2 ^ 256))
        then UInt256.ofNat 1 else UInt256.ofNat 0 := by
  rw [sgt_eq_slt, slt_ofNat]

/-- `not` on the value of a word. -/
theorem complement_val (a : UInt256) : a.complement.val.val = 2 ^ 256 - 1 - a.val.val := by
  have h : a.val.val < 2 ^ 256 := a.val.isLt
  show (2 ^ 256 - (a.val.val + 1) % 2 ^ 256 + 0) % 2 ^ 256 = _
  omega

/-- `sar(s, x)`: a non-negative `x` is shifted right as `shr` does; a negative one is the complement
of its shifted complement, so ones come in from the left. -/
@[simp] theorem sar_ofNat (s x : Nat) :
    (UInt256.ofNat s).sar (UInt256.ofNat x)
      = if x % 2 ^ 256 < 2 ^ 255 then
          if 256 ≤ s % 2 ^ 256 then UInt256.ofNat 0
          else UInt256.ofNat ((x % 2 ^ 256) >>> (s % 2 ^ 256))
        else
          if 256 ≤ s % 2 ^ 256 then UInt256.ofNat (2 ^ 256 - 1)
          else UInt256.ofNat (2 ^ 256 - 1 - (2 ^ 256 - 1 - x % 2 ^ 256) >>> (s % 2 ^ 256)) := by
  have hneg : UInt256.sltBool (UInt256.ofNat x) ⟨0⟩ = decide (¬ x % 2 ^ 256 < 2 ^ 255) := by
    have h0 : ¬ (UInt256.toNat ⟨0⟩ ≥ 2 ^ 255) := by decide
    have hl : ¬ (UInt256.ofNat x < ⟨0⟩) := Nat.not_lt_zero _
    unfold UInt256.sltBool
    rw [toNat_ofNat]
    by_cases h : x % 2 ^ 256 < 2 ^ 255
    · simp only [ge_iff_le, Nat.not_le.2 h, h0, hl, h, ite_false, decide_false, not_true_eq_false]
    · simp only [ge_iff_le, Nat.not_lt.1 h, h0, h, ite_true, ite_false, not_false_eq_true, decide_true]
  have hc : (UInt256.ofNat x).complement = UInt256.ofNat (2 ^ 256 - 1 - x % 2 ^ 256) := by
    apply ext'
    rw [complement_val, val_ofNat, val_ofNat]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  unfold UInt256.sar
  rw [hneg]
  by_cases h : x % 2 ^ 256 < 2 ^ 255
  · simp only [h, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, ite_true]
    exact shiftRight_ofNat x s
  · simp only [h, not_false_eq_true, decide_true, ite_true, ite_false]
    rw [hc]
    show UInt256.complement (UInt256.shiftRight _ _) = _
    rw [shiftRight_ofNat, Nat.mod_eq_of_lt (a := 2 ^ 256 - 1 - x % 2 ^ 256) (by omega)]
    by_cases hs : 256 ≤ s % 2 ^ 256
    · rw [ite_eq_left hs, ite_eq_left hs]; rfl
    · rw [ite_eq_right hs, ite_eq_right hs]
      have hle : (2 ^ 256 - 1 - x % 2 ^ 256) >>> (s % 2 ^ 256) ≤ 2 ^ 256 - 1 - x % 2 ^ 256 := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
      generalize (2 ^ 256 - 1 - x % 2 ^ 256) >>> (s % 2 ^ 256) = y at hle ⊢
      apply ext'
      rw [complement_val, val_ofNat, val_ofNat, Nat.mod_eq_of_lt (a := y) (by omega)]
      exact (Nat.mod_eq_of_lt (by omega)).symm

/-- Bit `p` of `y` is the top bit of its low `p + 1` bits. -/
theorem and_two_pow_eq_zero_iff (y p : Nat) : y &&& 2 ^ p = 0 ↔ y % 2 ^ (p + 1) < 2 ^ p := by
  have hp := Nat.two_pow_pos p
  have hl := Nat.mod_lt y hp
  have hbit : y &&& 2 ^ p = 0 ↔ y.testBit p = false := by
    constructor
    · intro h
      have := congrArg (Nat.testBit · p) h
      simpa [Nat.testBit_and, Nat.testBit_two_pow_self] using this
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; simp [h]
      · simp [hi]
  rw [hbit, Nat.testBit_eq_decide_div_mod_eq, Nat.mod_pow_succ]
  rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ p) with h | h <;> simp [h]
  omega

/-- Setting every bit from `p` to 255. -/
theorem or_high_ones (y p : Nat) (hy : y < 2 ^ 256) (hp : p ≤ 256) :
    y ||| (2 ^ 256 - 2 ^ p) = y % 2 ^ p + (2 ^ 256 - 2 ^ p) := by
  have hm : 2 ^ 256 - 2 ^ p = 2 ^ p * (2 ^ (256 - p) - 1) := by
    rw [Nat.mul_sub, ← Nat.pow_add, Nat.add_sub_cancel' hp, Nat.mul_one]
  rw [Nat.add_comm, hm]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _)),
    Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  by_cases h : i < p
  · simp [h, Nat.not_le.2 h]
  · have h' : p ≤ i := Nat.not_lt.1 h
    by_cases hi : i < 256
    · simp [h, h', show i - p < 256 - p by omega]
    · have : y.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h, h', this]

/-- `signextend(k, x)` reads the low `k + 1` bytes of `x` as a signed number: with `w = 8 * (k + 1)`,
it keeps the low `w` bits when their top bit is zero, and fills the bits above them with ones when it
is one. For `k > 31` it is `x`. -/
@[simp] theorem signextend_ofNat (k x : Nat) :
    (UInt256.ofNat k).signextend (UInt256.ofNat x)
      = if 31 < k % 2 ^ 256 then UInt256.ofNat x
        else if x % 2 ^ (8 * (k % 2 ^ 256 + 1)) < 2 ^ (8 * (k % 2 ^ 256) + 7) then
          UInt256.ofNat (x % 2 ^ (8 * (k % 2 ^ 256 + 1)))
        else UInt256.ofNat
          (x % 2 ^ (8 * (k % 2 ^ 256 + 1)) + (2 ^ 256 - 2 ^ (8 * (k % 2 ^ 256 + 1)))) := by
  unfold UInt256.signextend
  rw [toNat_ofNat]
  generalize hj : k % 2 ^ 256 = j
  by_cases h : 31 < j
  · rw [ite_eq_right (Nat.not_le.2 h), ite_eq_left h]
  rw [ite_eq_left (Nat.not_lt.1 h), ite_eq_right h]
  have hbit : UInt256.ofNat k * ⟨8⟩ + ⟨7⟩ = UInt256.ofNat (8 * j + 7) := by
    apply ext'
    show ((UInt256.ofNat k).val.val * 8 % 2 ^ 256 + 7) % 2 ^ 256 = _
    rw [val_ofNat, val_ofNat, hj]
    omega
  have hsign : (⟨1⟩ : UInt256) <<< UInt256.ofNat (8 * j + 7) = UInt256.ofNat (2 ^ (8 * j + 7)) := by
    show UInt256.shiftLeft (UInt256.ofNat 1) _ = _
    rw [shiftLeft_ofNat, Nat.mod_eq_of_lt (a := 8 * j + 7) (by omega), ite_eq_right (by omega),
      Nat.mod_eq_of_lt (a := 1) (by decide), Nat.one_shiftLeft, ofNat_mod]
  have hw : 8 * (j + 1) = 8 * j + 7 + 1 := by omega
  have hp : 8 * j + 7 < 256 := by omega
  rw [hw]
  generalize 8 * j + 7 = p at hbit hsign hp ⊢
  have hple : 2 ^ (p + 1) ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)
  have hplt : 2 ^ p < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) hp
  have hpos := Nat.two_pow_pos p
  have hsucc : 2 ^ (p + 1) = 2 ^ p * 2 := Nat.pow_succ _ _
  have hmod : x % 2 ^ 256 % 2 ^ (p + 1) = x % 2 ^ (p + 1) :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  have hmod' : x % 2 ^ 256 % 2 ^ p = x % 2 ^ p :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  have hlow : x % 2 ^ (p + 1) = x % 2 ^ p + 2 ^ p * (x / 2 ^ p % 2) := Nat.mod_pow_succ
  have hl := Nat.mod_lt x hpos
  show (if UInt256.ofNat x &&& (⟨1⟩ <<< (UInt256.ofNat k * ⟨8⟩ + ⟨7⟩)) ≠ ⟨0⟩ then
      UInt256.ofNat x ||| (UInt256.size.toUInt256 - (⟨1⟩ <<< (UInt256.ofNat k * ⟨8⟩ + ⟨7⟩)))
    else UInt256.ofNat x &&& ((⟨1⟩ <<< (UInt256.ofNat k * ⟨8⟩ + ⟨7⟩)) - ⟨1⟩)) = _
  rw [hbit, hsign]
  have hcond : UInt256.ofNat x &&& UInt256.ofNat (2 ^ p) = ⟨0⟩ ↔ x % 2 ^ (p + 1) < 2 ^ p := by
    show UInt256.land _ _ = UInt256.ofNat 0 ↔ _
    rw [land_ofNat, ofNat_eq_ofNat, Nat.mod_eq_of_lt hplt, Nat.zero_mod,
      Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ hplt), and_two_pow_eq_zero_iff, hmod]
  by_cases hc : x % 2 ^ (p + 1) < 2 ^ p
  · rw [ite_eq_right (not_not.2 (hcond.2 hc)), ite_eq_left hc]
    show UInt256.land _ (UInt256.sub _ (UInt256.ofNat 1)) = _
    have h1 : (UInt256.ofNat (2 ^ p)).sub (UInt256.ofNat 1) = UInt256.ofNat (2 ^ p - 1) := by
      rw [sub_ofNat]; exact congrArg UInt256.ofNat (by omega)
    rw [h1, land_ofNat, Nat.mod_eq_of_lt (a := 2 ^ p - 1) (by omega),
      Nat.and_two_pow_sub_one_eq_mod, hmod']
    congr 1
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ p) with h2 | h2 <;> rw [h2] at hlow <;> omega
  · rw [ite_eq_left (fun h' => hc (hcond.1 h')), ite_eq_right hc]
    show UInt256.lor _ (UInt256.sub (UInt256.ofNat (2 ^ 256)) _) = _
    have h1 : (UInt256.ofNat (2 ^ 256)).sub (UInt256.ofNat (2 ^ p)) = UInt256.ofNat (2 ^ 256 - 2 ^ p) := by
      rw [sub_ofNat]; exact congrArg UInt256.ofNat (by omega)
    rw [h1, lor_ofNat, Nat.mod_eq_of_lt (a := 2 ^ 256 - 2 ^ p) (by omega),
      or_high_ones _ _ (Nat.mod_lt _ (by decide)) (by omega), hmod']
    congr 1
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ p) with h2 | h2 <;> rw [h2] at hlow <;> omega

/-- The distance of the signed value of the word `x` from zero. -/
@[simp] def magnitude (x : Nat) : Nat := if 2 ^ 255 ≤ x then 2 ^ 256 - x else x

theorem neg_val (a : UInt256) : (a.val * (-1)).val = (2 ^ 256 - a.val.val) % 2 ^ 256 := by
  have h : a.val.val < 2 ^ 256 := a.val.isLt
  have h1 : (-1 : Fin UInt256.size).val = 2 ^ 256 - 1 := by decide
  rw [Fin.val_mul, h1]
  show a.val.val * (2 ^ 256 - 1) % 2 ^ 256 = _
  rcases Nat.eq_zero_or_pos a.val.val with h0 | h0
  · rw [h0, Nat.zero_mul, Nat.sub_zero, Nat.mod_self, Nat.zero_mod]
  · have : a.val.val * (2 ^ 256 - 1) = (2 ^ 256 - a.val.val) + 2 ^ 256 * (a.val.val - 1) := by
      obtain ⟨k, hk⟩ : ∃ k, a.val.val = k + 1 := ⟨a.val.val - 1, by omega⟩
      rw [hk] at h ⊢
      omega
    rw [this, Nat.add_mul_mod_self_left]

theorem abs_val (a : UInt256) : a.abs.val.val = magnitude a.val.val := by
  have h : a.val.val < 2 ^ 256 := a.val.isLt
  unfold UInt256.abs magnitude
  rw [toNat_eq]
  by_cases hs : 2 ^ 255 ≤ a.val.val
  · rw [ite_eq_left hs, ite_eq_left hs]
    show (a.val * (-1)).val = _
    rw [neg_val]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [ite_eq_right hs, ite_eq_right hs]

theorem div_val (a b : UInt256) : (a / b).val.val = a.val.val / b.val.val := rfl

/-- `sdiv(a, b)` divides the magnitudes, rounding toward zero, and negates the quotient when the
signs differ. Division by zero gives zero, and `-2 ^ 255 / -1` gives `-2 ^ 255` again. -/
@[simp] theorem sdiv_ofNat (a b : Nat) :
    (UInt256.ofNat a).sdiv (UInt256.ofNat b)
      = if (2 ^ 255 ≤ a % 2 ^ 256 ↔ 2 ^ 255 ≤ b % 2 ^ 256) then
          UInt256.ofNat (magnitude (a % 2 ^ 256) / magnitude (b % 2 ^ 256))
        else UInt256.ofNat (2 ^ 256 - magnitude (a % 2 ^ 256) / magnitude (b % 2 ^ 256)) := by
  have hlt : ∀ x y : Nat, magnitude (x % 2 ^ 256) / y < 2 ^ 256 := fun x y =>
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by unfold magnitude; split <;> omega)
  unfold UInt256.sdiv
  rw [toNat_ofNat, toNat_ofNat]
  by_cases ha : 2 ^ 255 ≤ a % 2 ^ 256 <;> by_cases hb : 2 ^ 255 ≤ b % 2 ^ 256 <;>
    simp only [ha, hb, ite_true, ite_false, iff_true, iff_false, not_true_eq_false] <;>
    apply ext'
  · rw [div_val, abs_val, abs_val, val_ofNat, val_ofNat, val_ofNat, Nat.mod_eq_of_lt (hlt _ _)]
  · show (UInt256.val _ * (-1)).val = _
    rw [neg_val, div_val, abs_val, val_ofNat, val_ofNat, val_ofNat]
    simp only [magnitude, hb, ite_false]
  · show (UInt256.val _ * (-1)).val = _
    rw [neg_val, div_val, abs_val, val_ofNat, val_ofNat, val_ofNat]
    simp only [magnitude, ha, ite_false]
  · rw [div_val, val_ofNat, val_ofNat, val_ofNat]
    have := hlt a (b % 2 ^ 256)
    simp only [magnitude, ha, hb, ite_false] at this ⊢
    rw [Nat.mod_eq_of_lt this]

/-- `smod(a, b)` is the remainder of the magnitudes with the sign of `a`; zero when `b = 0`. -/
@[simp] theorem smod_ofNat (a b : Nat) :
    (UInt256.ofNat a).smod (UInt256.ofNat b)
      = if b % 2 ^ 256 = 0 then UInt256.ofNat 0
        else if 2 ^ 255 ≤ a % 2 ^ 256 then
          UInt256.ofNat (2 ^ 256 - magnitude (a % 2 ^ 256) % magnitude (b % 2 ^ 256))
        else UInt256.ofNat (magnitude (a % 2 ^ 256) % magnitude (b % 2 ^ 256)) := by
  unfold UInt256.smod
  rw [toNat_ofNat]
  by_cases hb : b % 2 ^ 256 = 0
  · simp only [hb, beq_self_eq_true, ite_true]; rfl
  have hpos : 0 < magnitude (b % 2 ^ 256) := by unfold magnitude; split <;> omega
  have hr : ((UInt256.ofNat a).abs % (UInt256.ofNat b).abs).toNat
      = magnitude (a % 2 ^ 256) % magnitude (b % 2 ^ 256) := by
    show (UInt256.mod _ _).val.val = _
    unfold UInt256.mod
    have h0 : ((UInt256.ofNat b).abs.val == 0) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have := congrArg Fin.val h
      rw [abs_val, val_ofNat] at this
      exact absurd this (Nat.ne_of_gt hpos)
    rw [h0]
    show (UInt256.abs _).val.val % (UInt256.abs _).val.val = _
    rw [abs_val, abs_val, val_ofNat, val_ofNat]
  rw [hr]
  have hb' : (b % 2 ^ 256 == 0) = false := beq_eq_false_iff_ne.2 hb
  simp only [hb', hb, Bool.false_eq_true, ite_false]
  unfold UInt256.sgn
  rw [toNat_ofNat, eq0_ofNat]
  generalize hm : magnitude (a % 2 ^ 256) % magnitude (b % 2 ^ 256) = r
  by_cases ha : 2 ^ 255 ≤ a % 2 ^ 256
  · simp only [ha, ite_true]
    cases r with
    | zero => rfl
    | succ k =>
      have : (-1 : Int) * ((k + 1 : Nat) : Int) = Int.negSucc k := by omega
      rw [this]
      show UInt256.ofNat (UInt256.size - 1 - k) = _
      rw [size_eq, show 2 ^ 256 - 1 - k = 2 ^ 256 - (k + 1) by omega]
  · simp only [ha, ite_false]
    by_cases h0 : a % 2 ^ 256 = 0
    · have : r = 0 := by rw [← hm, h0]; simp
      simp only [h0, decide_true, ite_true, this]; rfl
    · simp only [h0, decide_false, Bool.false_eq_true, ite_false, Int.one_mul]; rfl

/-! Sanity checks. `2 ^ 256 - n` is the word of `-n`. -/

example : (UInt256.ofNat 0).sgt (UInt256.ofNat (2 ^ 256 - 1)) = UInt256.ofNat 1 := by simp
example : (UInt256.ofNat (2 ^ 256 - 1)).sgt (UInt256.ofNat 0) = UInt256.ofNat 0 := by simp
example : (UInt256.ofNat (2 ^ 256 - 1)).sgt (UInt256.ofNat (2 ^ 256 - 2)) = UInt256.ofNat 1 := by simp
example : (UInt256.ofNat 5).sgt (UInt256.ofNat 5) = UInt256.ofNat 0 := by simp
example : (UInt256.ofNat 2).signextend (UInt256.ofNat 0x7fffff) = UInt256.ofNat 0x7fffff := by simp
example : (UInt256.ofNat 2).signextend (UInt256.ofNat 0x800000)
    = UInt256.ofNat (2 ^ 256 - 0x800000) := by simp
example : (UInt256.ofNat 2).signextend (UInt256.ofNat 0xab000001) = UInt256.ofNat 1 := by simp
example : (UInt256.ofNat 31).signextend (UInt256.ofNat (2 ^ 255)) = UInt256.ofNat (2 ^ 255) := by simp
example : (UInt256.ofNat 32).signextend (UInt256.ofNat 0xff) = UInt256.ofNat 0xff := by simp
example : (UInt256.ofNat 1).sar (UInt256.ofNat 7) = UInt256.ofNat 3 := by simp
example : (UInt256.ofNat 1).sar (UInt256.ofNat (2 ^ 256 - 7)) = UInt256.ofNat (2 ^ 256 - 4) := by simp
example : (UInt256.ofNat 256).sar (UInt256.ofNat (2 ^ 256 - 7)) = UInt256.ofNat (2 ^ 256 - 1) := by simp
example : (UInt256.ofNat 256).sar (UInt256.ofNat 7) = UInt256.ofNat 0 := by simp
example : (UInt256.ofNat 7).sdiv (UInt256.ofNat 2) = UInt256.ofNat 3 := by simp
example : (UInt256.ofNat (2 ^ 256 - 7)).sdiv (UInt256.ofNat 2) = UInt256.ofNat (2 ^ 256 - 3) := by simp
example : (UInt256.ofNat 7).sdiv (UInt256.ofNat (2 ^ 256 - 2)) = UInt256.ofNat (2 ^ 256 - 3) := by simp
example : (UInt256.ofNat (2 ^ 256 - 7)).sdiv (UInt256.ofNat (2 ^ 256 - 2)) = UInt256.ofNat 3 := by simp
example : (UInt256.ofNat (2 ^ 256 - 7)).sdiv (UInt256.ofNat 0) = UInt256.ofNat 0 := by simp
example : (UInt256.ofNat (2 ^ 255)).sdiv (UInt256.ofNat (2 ^ 256 - 1)) = UInt256.ofNat (2 ^ 255) := by simp
example : (UInt256.ofNat 7).smod (UInt256.ofNat (2 ^ 256 - 4)) = UInt256.ofNat 3 := by simp
example : (UInt256.ofNat (2 ^ 256 - 7)).smod (UInt256.ofNat 4) = UInt256.ofNat (2 ^ 256 - 3) := by simp
example : (UInt256.ofNat (2 ^ 256 - 8)).smod (UInt256.ofNat 4) = UInt256.ofNat 0 := by simp
example : (UInt256.ofNat 7).smod (UInt256.ofNat 0) = UInt256.ofNat 0 := by simp

end Ratsol.UInt256
