import EvmYul.UInt256

/-!
# `UInt256` arithmetic on literals, for `simp`

EVMYulLean's `UInt256` operations do not reduce inside `simp` (its `DecidableEq` and `BEq` instances
are opaque to it). These lemmas rewrite each operation on `UInt256.ofNat` arguments into `Nat`
arithmetic modulo `2^256`, which `simp`'s `Nat` simprocs evaluate when the arguments are numerals.
On symbolic arguments they do nothing.

Note on precedence: `>>>`, `<<<`, `&&&`, `|||` bind tighter than `%`, so the statements bracket
`(a % 2 ^ 256)` explicitly.
-/

namespace Ratsol.UInt256

open EvmYul

theorem size_eq : UInt256.size = 2 ^ 256 := rfl

/-- `⟨0⟩`, `⟨1⟩`, ... as written in EVMYulLean become `UInt256.ofNat` literals, the normal form here.
`no_index` is needed because `simp` does not match a variable against a raw numeral. -/
@[simp] theorem mk_ofNat (n : Nat) : (UInt256.mk (no_index (OfNat.ofNat n)) : UInt256) = UInt256.ofNat n := rfl

theorem val_ofNat (n : Nat) : (UInt256.ofNat n).val.val = n % 2 ^ 256 := rfl

/-- `calldataload(p)` reads from byte `p.toNat`; with this, a literal offset becomes a number. -/
@[simp] theorem toNat_ofNat (n : Nat) : (UInt256.ofNat n).toNat = n % 2 ^ 256 := rfl

theorem ext' {a b : UInt256} (h : a.val.val = b.val.val) : a = b := by
  cases a; cases b; simp only [UInt256.mk.injEq]; exact Fin.ext h

@[simp] theorem ofNat_eq_ofNat (a b : Nat) :
    UInt256.ofNat a = UInt256.ofNat b ↔ a % 2 ^ 256 = b % 2 ^ 256 :=
  ⟨fun h => by simpa [val_ofNat] using congrArg (fun x : UInt256 => x.val.val) h,
   fun h => ext' (by simpa [val_ofNat] using h)⟩

/-- Not a `simp` lemma: the normal form keeps arguments reduced below `2^256`. -/
theorem ofNat_mod (a : Nat) : UInt256.ofNat (a % 2 ^ 256) = UInt256.ofNat a :=
  ext' (by simp [val_ofNat])

/-- Any word is the literal of its value; used to bring a symbolic word into `ofNat` form. -/
theorem ofNat_toNat (a : UInt256) : UInt256.ofNat a.toNat = a :=
  ext' (by rw [val_ofNat]; exact Nat.mod_eq_of_lt a.val.isLt)

theorem toNat_lt (a : UInt256) : a.toNat < 2 ^ 256 := a.val.isLt

/-- Any word is the literal of a number below `2 ^ 256`; used to replace a symbolic word by a
symbolic number. -/
theorem exists_ofNat (a : UInt256) : ∃ v, v < 2 ^ 256 ∧ a = UInt256.ofNat v :=
  ⟨a.toNat, toNat_lt a, (ofNat_toNat a).symm⟩

set_option linter.unusedSimpArgs false in
@[simp] theorem lt_ofNat (a b : Nat) :
    (UInt256.ofNat a).lt (UInt256.ofNat b)
      = if a % 2 ^ 256 < b % 2 ^ 256 then UInt256.ofNat 1 else UInt256.ofNat 0 := by
  unfold UInt256.lt UInt256.fromBool Bool.toUInt256
  have : (UInt256.ofNat a < UInt256.ofNat b) ↔ a % 2 ^ 256 < b % 2 ^ 256 := Iff.rfl
  by_cases h : a % 2 ^ 256 < b % 2 ^ 256 <;> simp [this, h]

/-- `gt(a, b)` is `lt(b, a)`; stated with the operands in that order so it meets `lt_ofNat`'s form. -/
@[simp] theorem gt_ofNat (a b : Nat) :
    (UInt256.ofNat a).gt (UInt256.ofNat b)
      = if b % 2 ^ 256 < a % 2 ^ 256 then UInt256.ofNat 1 else UInt256.ofNat 0 :=
  lt_ofNat b a

set_option linter.unusedSimpArgs false in
@[simp] theorem eq_ofNat (a b : Nat) :
    (UInt256.ofNat a).eq (UInt256.ofNat b)
      = if a % 2 ^ 256 = b % 2 ^ 256 then UInt256.ofNat 1 else UInt256.ofNat 0 := by
  unfold UInt256.eq UInt256.fromBool Bool.toUInt256
  by_cases h : a % 2 ^ 256 = b % 2 ^ 256 <;> simp [h]

@[simp] theorem isZero_ofNat (a : Nat) :
    (UInt256.ofNat a).isZero = if a % 2 ^ 256 = 0 then UInt256.ofNat 1 else UInt256.ofNat 0 := by
  unfold UInt256.isZero UInt256.fromBool Bool.toUInt256 UInt256.eq0
  have hb : (UInt256.ofNat a == ⟨0⟩) = decide (a % 2 ^ 256 = 0) := by
    show decide ((UInt256.ofNat a).val = (0 : Fin UInt256.size)) = _
    congr 1
    apply propext
    rw [Fin.ext_iff, val_ofNat]
    exact Iff.rfl
  rw [hb]
  by_cases h : a % 2 ^ 256 = 0
  · rw [ite_eq_left h]; simp only [decide_eq_true h, ite_true]
  · rw [ite_eq_right h]; simp only [decide_eq_false h]; rfl

@[simp] theorem shiftRight_ofNat (a s : Nat) :
    (UInt256.ofNat a).shiftRight (UInt256.ofNat s)
      = if 256 ≤ s % 2 ^ 256 then UInt256.ofNat 0 else UInt256.ofNat ((a % 2 ^ 256) >>> (s % 2 ^ 256)) := by
  unfold UInt256.shiftRight
  by_cases h : 256 ≤ s % 2 ^ 256
  · rw [ite_eq_left h, ite_eq_left (show (UInt256.ofNat s).val ≥ 256 from by
      show 256 ≤ (UInt256.ofNat s).val.val; rw [val_ofNat]; exact h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ (UInt256.ofNat s).val ≥ 256 from by
      show ¬ 256 ≤ (UInt256.ofNat s).val.val; rw [val_ofNat]; exact h)]
    apply ext'
    show ((UInt256.ofNat a).val.val >>> (UInt256.ofNat s).val.val) % UInt256.size = _
    rw [val_ofNat, val_ofNat, val_ofNat, size_eq]

@[simp] theorem shiftLeft_ofNat (a s : Nat) :
    (UInt256.ofNat a).shiftLeft (UInt256.ofNat s)
      = if 256 ≤ s % 2 ^ 256 then UInt256.ofNat 0 else UInt256.ofNat (((a % 2 ^ 256) <<< (s % 2 ^ 256)) % 2 ^ 256) := by
  unfold UInt256.shiftLeft
  by_cases h : 256 ≤ s % 2 ^ 256
  · rw [ite_eq_left h, ite_eq_left (show (UInt256.ofNat s).val ≥ 256 from by
      show 256 ≤ (UInt256.ofNat s).val.val; rw [val_ofNat]; exact h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ (UInt256.ofNat s).val ≥ 256 from by
      show ¬ 256 ≤ (UInt256.ofNat s).val.val; rw [val_ofNat]; exact h)]
    apply ext'
    show ((UInt256.ofNat a).val.val <<< (UInt256.ofNat s).val.val) % UInt256.size = _
    rw [val_ofNat, val_ofNat, val_ofNat, size_eq, Nat.mod_mod]

@[simp] theorem land_ofNat (a b : Nat) :
    (UInt256.ofNat a).land (UInt256.ofNat b) = UInt256.ofNat ((a % 2 ^ 256) &&& (b % 2 ^ 256)) := by
  apply ext'
  show ((UInt256.ofNat a).val.val &&& (UInt256.ofNat b).val.val) % UInt256.size = _
  rw [val_ofNat, val_ofNat, val_ofNat, size_eq]

@[simp] theorem lor_ofNat (a b : Nat) :
    (UInt256.ofNat a).lor (UInt256.ofNat b) = UInt256.ofNat ((a % 2 ^ 256) ||| (b % 2 ^ 256)) := by
  apply ext'
  show ((UInt256.ofNat a).val.val ||| (UInt256.ofNat b).val.val) % UInt256.size = _
  rw [val_ofNat, val_ofNat, val_ofNat, size_eq]

@[simp] theorem add_ofNat (a b : Nat) :
    (UInt256.ofNat a).add (UInt256.ofNat b) = UInt256.ofNat ((a + b) % 2 ^ 256) := by
  apply ext'
  show ((UInt256.ofNat a).val.val + (UInt256.ofNat b).val.val) % UInt256.size = _
  rw [val_ofNat, val_ofNat, val_ofNat, size_eq, ← Nat.add_mod, Nat.mod_mod]

@[simp] theorem sub_ofNat (a b : Nat) :
    (UInt256.ofNat a).sub (UInt256.ofNat b)
      = UInt256.ofNat ((a % 2 ^ 256 + (2 ^ 256 - b % 2 ^ 256)) % 2 ^ 256) := by
  apply ext'
  show ((UInt256.size - (UInt256.ofNat b).val.val) + (UInt256.ofNat a).val.val) % UInt256.size = _
  rw [val_ofNat, val_ofNat, val_ofNat, size_eq, Nat.add_comm, Nat.mod_mod]

/-- `sub(b, n)` for `n ≤ b`, as `sub_ofNat` leaves it. -/
theorem sub_mod (b n : Nat) (h : n ≤ b) (hb : b < 2 ^ 256) : (b + (2 ^ 256 - n)) % 2 ^ 256 = b - n := by
  omega

/-- `iszero` of a comparison result: push it into both branches, where `isZero_ofNat` evaluates it. -/
@[simp] theorem isZero_ite (p : Prop) [Decidable p] (a b : UInt256) :
    (if p then a else b).isZero = if p then a.isZero else b.isZero := by
  split <;> rfl

/-- `not(a)`, as `(2^256 - 1) - a`, so `sub_ofNat` evaluates it on literals. -/
@[simp] theorem lnot_eq (a : UInt256) : a.lnot = (UInt256.ofNat (2 ^ 256 - 1)).sub a := rfl

/-- Signed less-than on literals, following `UInt256.sltBool` (two's complement, sign bit `2^255`). -/
@[simp] theorem slt_ofNat (a b : Nat) :
    (UInt256.ofNat a).slt (UInt256.ofNat b)
      = if (if 2 ^ 255 ≤ a % 2 ^ 256 then (2 ^ 255 ≤ b % 2 ^ 256 → a % 2 ^ 256 < b % 2 ^ 256)
            else (b % 2 ^ 256 < 2 ^ 255 ∧ a % 2 ^ 256 < b % 2 ^ 256))
        then UInt256.ofNat 1 else UInt256.ofNat 0 := by
  have hlt : (UInt256.ofNat a < UInt256.ofNat b) ↔ a % 2 ^ 256 < b % 2 ^ 256 := Iff.rfl
  unfold UInt256.slt UInt256.fromBool Bool.toUInt256 UInt256.sltBool UInt256.toNat
  rw [val_ofNat, val_ofNat]
  simp only [hlt, ge_iff_le]
  generalize a % 2 ^ 256 = x
  generalize b % 2 ^ 256 = y
  generalize (2 : Nat) ^ 255 = c
  by_cases ha : c ≤ x <;> by_cases hb : c ≤ y <;> by_cases hxy : x < y <;>
    simp [ha, hb, hxy]

theorem land_val (w m : UInt256) : (UInt256.land w m).val.val = w.val.val &&& m.val.val := by
  simp only [UInt256.land, Fin.land, Fin.val_mk]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left w.val.isLt)

theorem lor_val (w m : UInt256) : (UInt256.lor w m).val.val = w.val.val ||| m.val.val := by
  simp only [UInt256.lor, Fin.lor, Fin.val_mk]
  have hw : w.val.val < 2 ^ 256 := w.val.isLt
  have hm : m.val.val < 2 ^ 256 := m.val.isLt
  exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow hw hm)

/-! Sanity checks: the lemmas evaluate typical `solc` constants. -/

example : ((UInt256.ofNat 36).lt (UInt256.ofNat 4)).isZero = UInt256.ofNat 1 := by simp
example : (UInt256.ofNat 36).gt (UInt256.ofNat 3) = UInt256.ofNat 1 := by simp
example : (UInt256.ofNat 3).gt (UInt256.ofNat 3) = UInt256.ofNat 0 := by simp
example : (flip UInt256.shiftLeft (UInt256.ofNat 160) (UInt256.ofNat 1)).sub (UInt256.ofNat 1)
    = UInt256.ofNat 0xffffffffffffffffffffffffffffffffffffffff := by simp [flip]
example : (⟨0⟩ : UInt256) = UInt256.ofNat 0 := by simp
example : flip UInt256.shiftRight (UInt256.ofNat 224) (UInt256.ofNat (0x13af4035 * 2^224)) = UInt256.ofNat 0x13af4035 := by simp [flip]
example : (flip UInt256.shiftLeft (UInt256.ofNat 160) (UInt256.ofNat 1)).sub (UInt256.ofNat 1) = UInt256.ofNat (2^160 - 1) := by simp [flip]
example : (UInt256.ofNat 330252341 = UInt256.ofNat 0x8da5cb5b) = False := by simp
example : ((UInt256.ofNat 36).add (UInt256.ofNat 3).lnot).slt (UInt256.ofNat 32) = UInt256.ofNat 0 := by
  simp

end Ratsol.UInt256
