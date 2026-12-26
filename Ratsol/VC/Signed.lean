import Ratsol.Math.Signed
import Ratsol.VC.Omega
import Ratsol.Yul.StepLemmas

/-!
# Signed numbers in symbolic execution

`solc` compiles signed code to `signextend`, `slt` and `sgt`. The lemmas about them in
`Ratsol.Yul.Signed` tell the cases of the sign apart with `if`s, which on symbolic words would double
the term at each operation. Here the same results are single terms, the ones a specification is
written with:

- `signextend_eq_signExtend`: `signextend(k, x)` is `signExtend` of the low `k + 1` bytes of `x`;
- `slt_eq_signedValue` and `sgt_eq_signedValue`: `slt` and `sgt` compare the integers the words stand
  for (`signedValue 256`).

`solc` cleans what it already cleaned, so the terms nest. `signExtend_mod`, `signExtend_mod_word` and
`signedValue_signExtend` take a value back out of its sign extension, which leaves the signed value the
specification reads: the fewer such terms a goal has, the fewer cases there are to try.

`vc_omega` knows both functions by the two cases of the sign (`Ratsol.VC.signProof?`).
`reduceSignedValue` computes the signed value of a literal, such as the bound `solc` compares a sum
with.
-/

namespace Ratsol.VC

open Lean Meta EvmYul Ratsol.Abi Ratsol.Math

/-- `signextend(k, x)` for one of the 32 bytes `k` of a word. -/
theorem signextend_eq_signExtend (k x : Nat) (hk : k < 32) :
    (UInt256.ofNat k).signextend (UInt256.ofNat x)
      = .ofNat (signExtend (8 * (k + 1)) (x % 2 ^ (8 * (k + 1)))) := by
  rw [Ratsol.UInt256.signextend_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide)),
    ite_eq_right (by omega), signExtend, show 8 * (k + 1) - 1 = 8 * k + 7 by omega]
  split <;> rfl

theorem slt_eq_signedValue (a b : Nat) :
    (UInt256.ofNat a).slt (UInt256.ofNat b)
      = if signedValue 256 (a % 2 ^ 256) < signedValue 256 (b % 2 ^ 256) then .ofNat 1
        else .ofNat 0 := by
  rw [Ratsol.UInt256.slt_ofNat]
  have ha := Nat.mod_lt a (Nat.two_pow_pos 256)
  have hb := Nat.mod_lt b (Nat.two_pow_pos 256)
  refine if_congr ?_ rfl rfl
  rw [signedValue_word, signedValue_word]
  split <;> split <;> split <;> omega

theorem sgt_eq_signedValue (a b : Nat) :
    (UInt256.ofNat a).sgt (UInt256.ofNat b)
      = if signedValue 256 (b % 2 ^ 256) < signedValue 256 (a % 2 ^ 256) then .ofNat 1
        else .ofNat 0 := by
  rw [Ratsol.UInt256.sgt_eq_slt, slt_eq_signedValue]

theorem signExtend_lt {bits x : Nat} (hb : bits ≤ 256) (hx : x < 2 ^ bits) :
    signExtend bits x < 2 ^ 256 := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) hb
  unfold signExtend; split <;> omega

/-- The low bits of a sign extension are the number extended. The modulus is written as a numeral, as
    in the goals. -/
theorem signExtend_mod {bits x p : Nat} (hp : 2 ^ bits = p) (hb : bits ≤ 256) (hx : x < p) :
    signExtend bits x % p = x := by
  subst hp
  unfold signExtend
  split
  · exact Nat.mod_eq_of_lt hx
  · obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 2 hb
    rw [show x + (2 ^ 256 - 2 ^ bits) = x + 2 ^ bits * (k - 1) by rw [Nat.mul_sub, ← hk, Nat.mul_one],
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

/-- A sign extension fits in a word. -/
theorem signExtend_mod_word {bits x : Nat} (hb : bits ≤ 256) (hx : x < 2 ^ bits) :
    signExtend bits x
        % 115792089237316195423570985008687907853269984665640564039457584007913129639936
      = signExtend bits x := Nat.mod_eq_of_lt (signExtend_lt hb hx)

/-- The word of a sign extension stands for the same integer as the number extended. -/
theorem signedValue_signExtend {bits x : Nat} (h0 : 0 < bits) (hb : bits ≤ 256) :
    signedValue 256 (signExtend bits x) = signedValue bits x := by
  have hle := Nat.pow_le_pow_right (n := 2) (by decide) hb
  have hhalf : 2 ^ (bits - 1) ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by omega)
  have hdouble : 2 ^ bits = 2 * 2 ^ (bits - 1) := by
    rw [← Nat.pow_succ']; exact congrArg (2 ^ ·) (by omega)
  have hcast : ((2 ^ bits : Nat) : Int) = 2 ^ bits := by push_cast; rfl
  rw [signedValue_word, signExtend, signedValue]
  split
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ← hcast]; omega

/-! ### Sums of narrow numbers

`solc` adds and subtracts two `intN` narrower than a word as sign extensions, where nothing is lost,
then compares the result with the ends of `intN` and keeps its low bits. `sub(a, b)` is
`a + (2 ^ 256 - b)` in the goals (`Ratsol.UInt256.sub_ofNat`). -/

/-- What is needed of a narrow number and its sign extension, for `omega`. -/
theorem signExtend_narrow {bits x : Nat} (h0 : 0 < bits) (hb : bits < 256) (hx : x < 2 ^ bits) :
    signExtend bits x < 2 ^ 256 ∧ -2 ^ 254 ≤ signedValue bits x ∧ signedValue bits x < 2 ^ 254 ∧
      ((signExtend bits x : Int) = signedValue bits x ∨
        (signExtend bits x : Int) = signedValue bits x + 2 ^ 256) := by
  have hhalf : 2 ^ (bits - 1) ≤ 2 ^ 254 := Nat.pow_le_pow_right (by decide) (by omega)
  have hdouble : 2 ^ bits = 2 * 2 ^ (bits - 1) := by
    rw [← Nat.pow_succ']; exact congrArg (2 ^ ·) (by omega)
  have hcast : ((2 ^ bits : Nat) : Int) = 2 ^ bits := by push_cast; rfl
  unfold signExtend signedValue
  rw [← hcast]
  split <;> omega

theorem signedValue_add_signExtend {bits x y : Nat} (h0 : 0 < bits) (hb : bits < 256)
    (hx : x < 2 ^ bits) (hy : y < 2 ^ bits) :
    signedValue 256 ((signExtend bits x + signExtend bits y)
        % 115792089237316195423570985008687907853269984665640564039457584007913129639936)
      = signedValue bits x + signedValue bits y := by
  have := signExtend_narrow h0 hb hx
  have := signExtend_narrow h0 hb hy
  rw [signedValue_word]
  split <;> omega

theorem signedValue_sub_signExtend {bits x y : Nat} (h0 : 0 < bits) (hb : bits < 256)
    (hx : x < 2 ^ bits) (hy : y < 2 ^ bits) :
    signedValue 256 ((signExtend bits x +
          (115792089237316195423570985008687907853269984665640564039457584007913129639936 - signExtend bits y))
        % 115792089237316195423570985008687907853269984665640564039457584007913129639936)
      = signedValue bits x - signedValue bits y := by
  have := signExtend_narrow h0 hb hx
  have := signExtend_narrow h0 hb hy
  rw [signedValue_word]
  split <;> omega

/-- The low bits of the sum are those of the sum of the numbers extended. -/
theorem add_signExtend_mod {bits x y p : Nat} (hp : 2 ^ bits = p) (hb : bits ≤ 256) (hx : x < p)
    (hy : y < p) : (signExtend bits x + signExtend bits y) % p = (x + y) % p := by
  rw [Nat.add_mod, signExtend_mod hp hb hx, signExtend_mod hp hb hy]

theorem sub_signExtend_mod {bits x y p : Nat} (hp : 2 ^ bits = p) (hb : bits ≤ 256) (hx : x < p)
    (hy : y < p) :
    (signExtend bits x +
        (115792089237316195423570985008687907853269984665640564039457584007913129639936 - signExtend bits y)) % p
      = (x + (p - y)) % p := by
  have hylt : signExtend bits y < 2 ^ 256 := signExtend_lt hb (hp ▸ hy)
  have hy' := signExtend_mod hp hb hy
  obtain ⟨k, hk⟩ := hp ▸ Nat.pow_dvd_pow 2 hb
  -- `signExtend bits y = y + p * q`, and `2 ^ 256 = p * k`
  have hq := Nat.mod_add_div (signExtend bits y) p
  rw [hy'] at hq
  generalize signExtend bits y / p = q at hq
  have hqk : q < k := Nat.lt_of_mul_lt_mul_left (a := p) (by omega)
  have hsub : 115792089237316195423570985008687907853269984665640564039457584007913129639936
      - signExtend bits y = (p - y) + p * (k - 1 - q) := by
    have h1 : p * k = p * (k - 1 - q) + p * q + p := by
      rw [← Nat.mul_add, ← Nat.mul_succ]; exact congrArg (p * ·) (by omega)
    omega
  rw [hsub, ← Nat.add_assoc, Nat.add_mul_mod_self_left, Nat.add_mod, signExtend_mod hp hb hx,
    Nat.add_mod_mod]

/-! ### Flags

`solc` puts the condition under which a signed sum or difference overflows together from comparisons
with `iszero`, `and` and `or`. Each is a word chosen by a condition, 1 or 0, and so is the result: these
lemmas make it one `if`, on a condition that `vc_omega` reads. -/

theorem lor_flags (p q : Prop) [Decidable p] [Decidable q] :
    UInt256.lor (if p then .ofNat 1 else .ofNat 0) (if q then .ofNat 1 else .ofNat 0)
      = if p ∨ q then .ofNat 1 else .ofNat 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq] <;> decide

/-- `lor_flags`, as a simproc: `simp` tries it after the lemmas, so that `solc`'s check of an unsigned
    product, which joins two flags too, is recognized first (`Ratsol.VC.checked_mul_flag`). -/
simproc_decl joinFlags (UInt256.lor _ _) := fun e => do
  let (args, _, ty) ← forallMetaTelescope (← inferType (mkConst ``lor_flags))
  let_expr Eq _ lhs rhs := ty | return .continue
  unless ← withReducible (isDefEq lhs e) do return .continue
  return .visit
    { expr := ← instantiateMVars rhs
      proof? := some (← instantiateMVars (mkAppN (mkConst ``lor_flags) args)) }

theorem land_flags (p q : Prop) [Decidable p] [Decidable q] :
    UInt256.land (if p then .ofNat 1 else .ofNat 0) (if q then .ofNat 1 else .ofNat 0)
      = if p ∧ q then .ofNat 1 else .ofNat 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq] <;> decide

/-- `and(flag, 1)`, which `solc` leaves in the checks of its power function. -/
theorem land_flag_one (p : Prop) [Decidable p] :
    UInt256.land (if p then .ofNat 1 else .ofNat 0) (.ofNat 1)
      = if p then .ofNat 1 else .ofNat 0 := by
  by_cases h : p <;> simp only [h] <;> decide

theorem land_flag_not_left (p : Prop) [Decidable p] (w : UInt256) :
    UInt256.land (if p then .ofNat 0 else .ofNat 1) w
      = UInt256.land (if ¬p then .ofNat 1 else .ofNat 0) w := by
  by_cases h : p <;> simp [h]

theorem land_flag_not_right (p : Prop) [Decidable p] (w : UInt256) :
    UInt256.land w (if p then .ofNat 0 else .ofNat 1)
      = UInt256.land w (if ¬p then .ofNat 1 else .ofNat 0) := by
  by_cases h : p <;> simp [h]

theorem lor_flag_not_left (p : Prop) [Decidable p] (w : UInt256) :
    UInt256.lor (if p then .ofNat 0 else .ofNat 1) w
      = UInt256.lor (if ¬p then .ofNat 1 else .ofNat 0) w := by
  by_cases h : p <;> simp [h]

theorem lor_flag_not_right (p : Prop) [Decidable p] (w : UInt256) :
    UInt256.lor w (if p then .ofNat 0 else .ofNat 1)
      = UInt256.lor w (if ¬p then .ofNat 1 else .ofNat 0) := by
  by_cases h : p <;> simp [h]

/-- The signed value of a literal. -/
simproc_decl reduceSignedValue (signedValue _ _) := fun e => do
  let_expr signedValue bits x := e | return .continue
  let some b ← getNatValue? bits | return .continue
  let some n ← getNatValue? x | return .continue
  let v := toExpr (signedValue b n)
  return .done { expr := v, proof? := some (← mkDecideProof (← mkEq e v)) }

end Ratsol.VC
