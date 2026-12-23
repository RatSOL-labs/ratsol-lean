import RatsolTest.Range.Code
import Ratsol

/-!
# Range example: the packed fields

Range's four state variables, as `Ratsol.Layout.layout` places them (`fields_layout`); `lake exe
crossCheck` checks that `solc`'s `storageLayout` places them the same way:

| Variable | Type | Slot | Offset | Bytes |
|---|---|---|---|---|
| `low` | `uint128` | 0 | 0 | 16 |
| `high` | `uint128` | 0 | 16 | 16 |
| `keeper` | `address` | 1 | 0 | 20 |
| `frozen` | `bool` | 1 | 20 | 1 |

The lemmas below are `Ratsol.Layout`'s mask and shift lemmas for these fields, with the masks and the
modulus `2^256` as the numerals `yul_exec` leaves, so the proofs can hand them to `yul_exec` as they
are.
-/

namespace RatsolTest.Range

open EvmYul Ratsol.Layout

@[vc_unfold] def lowField : Field := ⟨0, 0, 16⟩
@[vc_unfold] def highField : Field := ⟨0, 16, 16⟩
@[vc_unfold] def keeperField : Field := ⟨1, 0, 20⟩
@[vc_unfold] def frozenField : Field := ⟨1, 20, 1⟩

/-- The fields are the ones the layout rule gives Range's declarations. -/
theorem fields_layout :
    (layout stateVars).map Placed.field = [lowField, highField, keeperField, frozenField] := by decide

theorem lowField_disjoint_highField : lowField.Disjoint highField := .inl (Nat.le_refl _)
theorem keeperField_disjoint_frozenField : keeperField.Disjoint frozenField := .inl (Nat.le_refl _)

/-- The word in slot `k` of storage `σ`, as a number (0 if the slot is absent). -/
@[vc_unfold] def word (σ : Storage) (k : Nat) : Nat := ((σ.find? (.ofNat k)).getD (.ofNat 0)).toNat

theorem word_lt (σ : Storage) (k : Nat) : word σ k < 2 ^ 256 :=
  ((σ.find? (.ofNat k)).getD (.ofNat 0)).val.isLt

/-- The slot, as `sload` reads it. -/
theorem getD_find?_eq_word (σ : Storage) (k : Nat) :
    (σ.find? (.ofNat k)).getD (.ofNat 0) = .ofNat (word σ k) :=
  (Ratsol.UInt256.ofNat_toNat _).symm

/-! ## Reads -/

/-- `and(w, 0xff..ff)` (128 bits) reads `low`. -/
theorem and_low (w : Nat) : w &&& 340282366920938463463374607431768211455 = bits w 0 128 :=
  and_two_pow_sub_one w 128

/-- `shr(128, w)` reads `high`. -/
theorem shr_high {w : Nat} (hw : w < 2 ^ 256) : w >>> 128 = bits w 128 128 :=
  shiftRight_eq_bits hw 128

/-- `and(w, sub(shl(160, 1), 1))` reads `keeper`. -/
theorem and_keeper (w : Nat) : w &&& 1461501637330902918203684832716283019655932542975 = bits w 0 160 :=
  and_two_pow_sub_one w 160

/-- `and(shr(160, w), 0xff)` reads `frozen`. -/
theorem shr_and_frozen (w : Nat) : w >>> 160 &&& 255 = bits w 160 8 :=
  shiftRight_and_two_pow_sub_one w 160 8

/-! ## Reduction modulo `2^256`

`yul_exec` leaves `% 2^256` as the numeral `115792089237...`; these lemmas are stated with it. -/

theorem mod_word {w : Nat} (hw : w < 2 ^ 256) :
    w % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = w :=
  Nat.mod_eq_of_lt hw

theorem and_mod_word {w : Nat} (hw : w < 2 ^ 256) (c : Nat) :
    (w &&& c) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = w &&& c :=
  and_mod_two_pow hw c

theorem shr_mod_word {w : Nat} (hw : w < 2 ^ 256) (off : Nat) :
    (w >>> off) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = w >>> off :=
  shiftRight_mod_two_pow hw off

theorem mod_and_mod_word (a c : Nat) :
    (a % 115792089237316195423570985008687907853269984665640564039457584007913129639936 &&& c) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = a % 115792089237316195423570985008687907853269984665640564039457584007913129639936 &&& c :=
  mod_and_mod a c 256

theorem bits_mod_128 (w off : Nat) :
    bits w off 128 % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = bits w off 128 :=
  bits_mod_two_pow (n := 256) (by decide) w off

theorem bits_mod_160 (w off : Nat) :
    bits w off 160 % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = bits w off 160 :=
  bits_mod_two_pow (n := 256) (by decide) w off

theorem bits_mod_8 (w off : Nat) :
    bits w off 8 % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = bits w off 8 :=
  bits_mod_two_pow (n := 256) (by decide) w off

/-! ## Writes -/

/-- `or(and(w, not(0xff..ff)), x)` writes `low`. -/
theorem write_low {w : Nat} (hw : w < 2 ^ 256) {x : Nat} (hx : x < 2 ^ 128) :
    (w &&& 115792089237316195423570985008687907852929702298719625575994209400481361428480) ||| x
      = setBits w 0 128 x := by
  have := and_or_shiftLeft hw (off := 0) (width := 128) (by decide) hx
  simp only [Nat.reducePow, Nat.reduceSub, Nat.shiftLeft_zero, Nat.reduceXor] at this
  exact this

/-- `or(and(w, 0xff..ff), and(shl(128, x), not(0xff..ff)))` writes `high`. -/
theorem write_high {w : Nat} (hw : w < 2 ^ 256) (x : Nat) :
    bits w 0 128 ||| ((x <<< 128) % 115792089237316195423570985008687907853269984665640564039457584007913129639936
      &&& 115792089237316195423570985008687907852929702298719625575994209400481361428480)
      = setBits w 128 128 x := by
  have := bits_or_shiftLeft hw (off := 128) (by decide) x
  simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceXor] at this
  exact this

/-- `or(and(w, not(shl(160, 255))), and(shl(160, 1), shl(160, 255)))` writes `frozen := true`. -/
theorem write_frozen_true {w : Nat} (hw : w < 2 ^ 256) :
    (w &&& 115792089237316195423570984636004990333889740523700931696805413995650331181055)
      ||| 1461501637330902918203684832716283019655932542976 = setBits w 160 8 1 := by
  have := and_or_shiftLeft hw (off := 160) (width := 8) (v := 1) (by decide) (by decide)
  simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceXor] at this
  exact this

/-- `or(and(w, not(shl(160, 255))), and(shl(160, 0), shl(160, 255)))` writes `frozen := false`; the
second operand is 0. -/
theorem write_frozen_false {w : Nat} (hw : w < 2 ^ 256) :
    w &&& 115792089237316195423570984636004990333889740523700931696805413995650331181055
      = setBits w 160 8 0 := by
  have := and_or_shiftLeft hw (off := 160) (width := 8) (v := 0) (by decide) (by decide)
  simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceShiftLeft, Nat.reduceXor, Nat.zero_shiftLeft,
    Nat.or_zero] at this
  exact this

end RatsolTest.Range
