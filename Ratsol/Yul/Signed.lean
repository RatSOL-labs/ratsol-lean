import Ratsol.Yul.UInt256

/-!
# Signed operations on literals, for `simp`

The EVM reads a word as a signed number in two's complement: a word `x` below `2 ^ 255` is `x`, and
any other word is `x - 2 ^ 256`. These lemmas do for `sgt` and `sar`
what `Ratsol.Yul.UInt256` does for the unsigned operations: they rewrite each one on
`UInt256.ofNat` arguments into `Nat` arithmetic that `simp` evaluates when the arguments are
numerals. (`slt` is there too, as `slt_ofNat`: `solc` uses it to check the size of the calldata of
every function.)

When the shift of `sar` is a numeral and the word is symbolic, what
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

/-! Sanity checks. `2 ^ 256 - n` is the word of `-n`. -/

example : (UInt256.ofNat 0).sgt (UInt256.ofNat (2 ^ 256 - 1)) = UInt256.ofNat 1 := by simp
example : (UInt256.ofNat (2 ^ 256 - 1)).sgt (UInt256.ofNat 0) = UInt256.ofNat 0 := by simp
example : (UInt256.ofNat (2 ^ 256 - 1)).sgt (UInt256.ofNat (2 ^ 256 - 2)) = UInt256.ofNat 1 := by simp
example : (UInt256.ofNat 5).sgt (UInt256.ofNat 5) = UInt256.ofNat 0 := by simp
example : (UInt256.ofNat 1).sar (UInt256.ofNat 7) = UInt256.ofNat 3 := by simp
example : (UInt256.ofNat 1).sar (UInt256.ofNat (2 ^ 256 - 7)) = UInt256.ofNat (2 ^ 256 - 4) := by simp
example : (UInt256.ofNat 256).sar (UInt256.ofNat (2 ^ 256 - 7)) = UInt256.ofNat (2 ^ 256 - 1) := by simp
example : (UInt256.ofNat 256).sar (UInt256.ofNat 7) = UInt256.ofNat 0 := by simp

end Ratsol.UInt256
