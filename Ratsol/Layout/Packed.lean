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
