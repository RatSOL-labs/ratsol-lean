/-!
# Storage layout: packed fields

Solidity packs state variables smaller than 32 bytes into one slot, in declaration order, as long as
they fit: two `uint128` share a slot, as do an `address` and a `bool` (the Solidity documentation,
"Layout of State Variables in Storage"). `solc`'s `storageLayout` output gives each variable a slot,
a byte offset within the slot's word, counted from its least significant byte, and a size in bytes.
`Field` is that description.

A slot is read and written as one 256-bit word, so a field is a range of bits of that word: `bits`
reads it and `setBits` writes it, keeping every other bit. Their two laws are the ones packed storage
relies on: reading a field after writing it gives the value written (`bits_setBits_self`), and
writing a field leaves every field that does not overlap it as it was (`bits_setBits_of_disjoint`).
Both are stated on natural numbers, the form `yul_exec` leaves slot words in.
-/

namespace Ratsol.Layout

/-- The `width` bits of `w` from bit `off`, as a number. -/
def bits (w off width : Nat) : Nat := w / 2 ^ off % 2 ^ width

/-- `w` with its `width` bits from bit `off` replaced by the low `width` bits of `v`: the bits below
`off`, then `v`, then the bits from `off + width` up. -/
def setBits (w off width v : Nat) : Nat :=
  2 ^ off * (2 ^ width * (w / 2 ^ (off + width)) + v % 2 ^ width) + w % 2 ^ off

theorem testBit_bits (w off width i : Nat) :
    (bits w off width).testBit i = (decide (i < width) && w.testBit (i + off)) := by
  unfold bits
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]

theorem testBit_setBits (w off width v i : Nat) :
    (setBits w off width v).testBit i
      = if off ≤ i ∧ i < off + width then v.testBit (i - off) else w.testBit i := by
  unfold setBits
  rw [Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  by_cases h1 : i < off
  · simp [h1, Nat.testBit_mod_two_pow, show ¬ off ≤ i by omega]
  · rw [ite_eq_right h1, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
    by_cases h2 : i - off < width
    · simp [h2, Nat.testBit_mod_two_pow, show off ≤ i ∧ i < off + width by omega]
    · rw [ite_eq_right h2, ite_eq_right (by omega), Nat.testBit_div_two_pow]
      congr 1; omega

/-- Reading the bits just written gives the value written, cut to the field's width. -/
theorem bits_setBits_self (w off width v : Nat) :
    bits (setBits w off width v) off width = v % 2 ^ width := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_bits, testBit_setBits, Nat.testBit_mod_two_pow]
  by_cases h : i < width <;> simp [h]
  intro h1; omega

/-- Writing bits leaves every range of bits that does not overlap them. -/
theorem bits_setBits_of_disjoint (w off width v off' width' : Nat)
    (h : off + width ≤ off' ∨ off' + width' ≤ off) :
    bits (setBits w off width v) off' width' = bits w off' width' := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_bits, testBit_bits, testBit_setBits]
  by_cases hi : i < width' <;> simp [hi]
  intro h1 h2; omega

/-- Writing bits below bit `n` into a word below `2 ^ n` gives a word below `2 ^ n`: a slot word
stays a 256-bit word. -/
theorem setBits_lt (w off width v n : Nat) (hw : w < 2 ^ n) (hn : off + width ≤ n) :
    setBits w off width v < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_setBits, ite_eq_right (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hi))

/-! ## Masks and shifts

`solc` reads a field with a mask (`and(w, 0xff..ff)`), a shift (`shr(128, w)`), or both
(`and(shr(160, w), 0xff)`), and writes one by clearing it with a mask and putting the shifted value
in (`or(and(w, not(mask)), shl(off, v))`; for a field that runs to the top of the word, it keeps the
bits below instead). `yul_exec` leaves these as `Nat` bit operations on the slot word. The lemmas
below turn them into `bits` and `setBits`. Their masks are written as powers of two, so a proof
instantiates them and lets `simp`'s `Nat` simprocs (`Nat.reducePow`, `Nat.reduceSub`,
`Nat.reduceXor`, `Nat.reduceShiftLeft`) turn them into the numerals the code has.
-/

theorem bits_lt (w off width : Nat) : bits w off width < 2 ^ width := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem bits_mod_two_pow {width n : Nat} (h : width ≤ n) (w off : Nat) :
    bits w off width % 2 ^ n = bits w off width :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (bits_lt _ _ _) (Nat.pow_le_pow_right (by decide) h))

/-- A mask of the low `k` bits reads the field at bit 0. -/
theorem and_two_pow_sub_one (w k : Nat) : w &&& (2 ^ k - 1) = bits w 0 k := by
  rw [Nat.and_two_pow_sub_one_eq_mod]; simp [bits]

/-- A shift, then a mask, reads the field at the shift. -/
theorem shiftRight_and_two_pow_sub_one (w off k : Nat) : w >>> off &&& (2 ^ k - 1) = bits w off k := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]; rfl

/-- A shift alone reads the field from the shift to the top of the word. -/
theorem shiftRight_eq_bits {w n : Nat} (hw : w < 2 ^ n) (off : Nat) : w >>> off = bits w off (n - off) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_shiftRight, testBit_bits]
  by_cases hi : i < n - off
  · simp [hi, Nat.add_comm]
  · simp only [hi, decide_false, Bool.false_and]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega)))

theorem shiftRight_mod_two_pow {w n : Nat} (hw : w < 2 ^ n) (off : Nat) : (w >>> off) % 2 ^ n = w >>> off :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _) hw)

theorem and_mod_two_pow {w n : Nat} (hw : w < 2 ^ n) (c : Nat) : (w &&& c) % 2 ^ n = w &&& c :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hw)

theorem mod_and_mod (a c n : Nat) : (a % 2 ^ n &&& c) % 2 ^ n = a % 2 ^ n &&& c :=
  and_mod_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) c

/-- Clear the field with a mask, then put the shifted value in. -/
theorem and_or_shiftLeft {w n : Nat} (hw : w < 2 ^ n) {off width v : Nat} (hn : off + width ≤ n)
    (hv : v < 2 ^ width) :
    (w &&& ((2 ^ n - 1) ^^^ ((2 ^ width - 1) <<< off))) ||| v <<< off = setBits w off width v := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one, testBit_setBits]
  by_cases h : off ≤ i ∧ i < off + width
  · have hi : i < n := by omega
    simp [h.1, hi, show i - off < width by omega]
    intro h'; omega
  · rw [ite_eq_right h]
    by_cases hi : i < n
    · by_cases h1 : off ≤ i
      · have h2 : ¬ i - off < width := by omega
        simp [h1, hi, h2, Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h2)))]
      · simp [h1, hi]
    · have hwi : w.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega)))
      have hvi : v.testBit (i - off) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hwi, hvi]

/-- Keep the bits below the field, then put the shifted value in, cut at bit `n`: the field runs to
the top of the word. -/
theorem bits_or_shiftLeft {w n : Nat} (hw : w < 2 ^ n) {off : Nat} (h : off ≤ n) (v : Nat) :
    bits w 0 off ||| ((v <<< off) % 2 ^ n &&& ((2 ^ n - 1) ^^^ (2 ^ off - 1)))
      = setBits w off (n - off) v := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, testBit_bits, testBit_setBits, Nat.add_zero]
  by_cases h1 : off ≤ i
  · by_cases hi : i < n
    · simp [h1, hi, show ¬ i < off by omega, show i < off + (n - off) by omega]
    · have hwi : w.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h1, hi, hwi, show ¬ i < off by omega, show ¬ i < off + (n - off) by omega]
  · simp [h1, show i < off by omega, show i < n by omega]

/-- `solc`'s write of the low `uint128` of a slot, `or(and(w, not(0xff..ff)), v)`, as `yul_exec`
leaves it. -/
example (w x : Nat) (hw : w < 2 ^ 256) (hx : x < 2 ^ 128) :
    (w &&& 115792089237316195423570985008687907852929702298719625575994209400481361428480) ||| x
      = setBits w 0 128 x := by
  have := and_or_shiftLeft hw (off := 0) (width := 128) (by decide) hx
  simp only [Nat.reducePow, Nat.reduceSub, Nat.shiftLeft_zero, Nat.reduceXor] at this
  exact this

/-- `solc`'s write of the high `uint128` of a slot, `or(and(w, 0xff..ff), and(shl(128, v),
not(0xff..ff)))`. -/
example (w x : Nat) (hw : w < 2 ^ 256) :
    bits w 0 128 ||| ((x <<< 128) % 2 ^ 256
      &&& 115792089237316195423570985008687907852929702298719625575994209400481361428480)
      = setBits w 128 128 x := by
  have := bits_or_shiftLeft hw (off := 128) (by decide) x
  simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceXor] at this
  exact this

/-- A state variable's place in storage, as `solc`'s `storageLayout` gives it: its slot, and its
offset and size in bytes within the slot's word, counted from the least significant byte. -/
structure Field where
  slot : Nat
  offset : Nat
  size : Nat
  deriving DecidableEq, Repr

namespace Field

/-- The field's value in its slot's word `w`. -/
def get (f : Field) (w : Nat) : Nat := bits w (8 * f.offset) (8 * f.size)

/-- The slot's word `w` with the field set to `v` (cut to the field's size). -/
def set (f : Field) (w v : Nat) : Nat := setBits w (8 * f.offset) (8 * f.size) v

/-- Two fields whose bytes do not overlap. Only meaningful for fields of the same slot. -/
def Disjoint (f g : Field) : Prop := f.offset + f.size ≤ g.offset ∨ g.offset + g.size ≤ f.offset

theorem Disjoint.symm {f g : Field} (h : f.Disjoint g) : g.Disjoint f := Or.symm h

/-- Reading a field after writing it gives the value written, cut to the field's size. -/
theorem get_set_self (f : Field) (w v : Nat) : f.get (f.set w v) = v % 2 ^ (8 * f.size) :=
  bits_setBits_self _ _ _ _

/-- Writing a field leaves every field of the same slot that does not overlap it. -/
theorem get_set_of_disjoint {f g : Field} (h : f.Disjoint g) (w v : Nat) :
    g.get (f.set w v) = g.get w :=
  bits_setBits_of_disjoint _ _ _ _ _ _ (by unfold Disjoint at h; omega)

/-- A field inside the 32-byte word keeps a 256-bit word below `2 ^ 256`. -/
theorem set_lt (f : Field) (h : f.offset + f.size ≤ 32) (w v : Nat) (hw : w < 2 ^ 256) :
    f.set w v < 2 ^ 256 :=
  setBits_lt _ _ _ _ _ hw (by omega)

end Field

/-! Sanity checks: two `uint128` in one slot, the second at byte 16. -/

example : (Field.mk 0 16 16).get (5 + 9 * 2 ^ 128) = 9 := by decide
example : (Field.mk 0 0 16).get (5 + 9 * 2 ^ 128) = 5 := by decide
example : (Field.mk 0 0 16).set (5 + 9 * 2 ^ 128) 3 = 3 + 9 * 2 ^ 128 := by decide
example : (Field.mk 0 16 16).set (5 + 9 * 2 ^ 128) 12 = 5 + 12 * 2 ^ 128 := by decide
example : (Field.mk 0 0 16).Disjoint (Field.mk 0 16 16) := .inl (Nat.le_refl _)

end Ratsol.Layout
