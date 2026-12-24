import Batteries.Tactic.OpenPrivate
import EvmYul.UInt256

/-!
# `UInt256` arithmetic on literals, for `simp`

EVMYulLean's `UInt256` operations do not reduce inside `simp` (its `DecidableEq` and `BEq` instances
are opaque to it). These lemmas rewrite each operation on `UInt256.ofNat` arguments into `Nat`
arithmetic modulo `2^256`, which `simp`'s `Nat` simprocs evaluate when the arguments are numerals.
On symbolic arguments they do nothing.

Note on precedence: `>>>` and `<<<` bind tighter than `%`, while `&&&`, `|||` and `^^^` bind looser,
so the statements bracket `(a % 2 ^ 256)` explicitly either way.

EVMYulLean computes `exp` by squaring in a private helper, `powAux`; it is opened here with
`open private` to prove that the result is the power modulo `2 ^ 256`.
-/

namespace Ratsol.UInt256

open EvmYul

open private powAux from EvmYul.UInt256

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

@[simp] theorem xor_ofNat (a b : Nat) :
    (UInt256.ofNat a).xor (UInt256.ofNat b) = UInt256.ofNat ((a % 2 ^ 256) ^^^ (b % 2 ^ 256)) := by
  apply ext'
  show ((UInt256.ofNat a).val.val ^^^ (UInt256.ofNat b).val.val) % UInt256.size = _
  rw [val_ofNat, val_ofNat, val_ofNat, size_eq]

/-- `byte(i, x)`: byte `i` of `x`, counted from the most significant byte; zero when `i > 31`.
EVMYulLean masks with `0xff`; here the mask is `% 256`. -/
@[simp] theorem byteAt_ofNat (i x : Nat) :
    (UInt256.ofNat i).byteAt (UInt256.ofNat x)
      = if 31 < i % 2 ^ 256 then UInt256.ofNat 0
        else UInt256.ofNat (((x % 2 ^ 256) >>> ((31 - i % 2 ^ 256) * 8)) % 256) := by
  unfold UInt256.byteAt
  have hgt : (UInt256.ofNat i > ⟨31⟩) ↔ 31 < i % 2 ^ 256 := by
    show (31 : Fin UInt256.size).val < (UInt256.ofNat i).val.val ↔ _
    rw [val_ofNat]; exact Iff.rfl
  by_cases h : 31 < i % 2 ^ 256
  · rw [ite_eq_left (hgt.mpr h), ite_eq_left h]; rfl
  · rw [ite_eq_right (fun h' => h (hgt.mp h')), ite_eq_right h]
    have hs : ¬ (UInt256.ofNat ((31 - (UInt256.ofNat i).toNat) * 8)).val ≥ 256 := by
      show ¬ 256 ≤ (UInt256.ofNat _).val.val
      rw [val_ofNat, toNat_ofNat]; omega
    show UInt256.land (UInt256.shiftRight _ _) _ = _
    unfold UInt256.shiftRight
    rw [ite_eq_right hs]
    apply ext'
    show (((UInt256.ofNat x).val.val >>> (UInt256.ofNat ((31 - (UInt256.ofNat i).toNat) * 8)).val.val)
      % UInt256.size &&& 255) % UInt256.size = _
    rw [val_ofNat, val_ofNat, toNat_ofNat, val_ofNat, size_eq,
      Nat.mod_eq_of_lt (a := (31 - i % 2 ^ 256) * 8) (by omega)]
    have h255 : (255 : Nat) = 2 ^ 8 - 1 := rfl
    rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 256)]
    rfl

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

@[simp] theorem mul_ofNat (a b : Nat) :
    (UInt256.ofNat a).mul (UInt256.ofNat b) = UInt256.ofNat ((a * b) % 2 ^ 256) := by
  apply ext'
  show ((UInt256.ofNat a).val.val * (UInt256.ofNat b).val.val) % UInt256.size = _
  rw [val_ofNat, val_ofNat, val_ofNat, size_eq, ← Nat.mul_mod, Nat.mod_mod]

/-- Division by zero gives zero, as `Nat` division does. -/
@[simp] theorem div_ofNat (a b : Nat) :
    (UInt256.ofNat a).div (UInt256.ofNat b) = UInt256.ofNat ((a % 2 ^ 256) / (b % 2 ^ 256)) := by
  apply ext'
  show (UInt256.ofNat a).val.val / (UInt256.ofNat b).val.val = _
  rw [val_ofNat, val_ofNat, val_ofNat, Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide)))]

/-- `mod(a, 0)` is zero, unlike `a % 0` on `Nat`, hence the case split. -/
@[simp] theorem mod_ofNat (a b : Nat) :
    (UInt256.ofNat a).mod (UInt256.ofNat b)
      = if b % 2 ^ 256 = 0 then UInt256.ofNat 0 else UInt256.ofNat ((a % 2 ^ 256) % (b % 2 ^ 256)) := by
  unfold UInt256.mod
  have hb : ((UInt256.ofNat b).val == 0) = decide (b % 2 ^ 256 = 0) := by
    show decide ((UInt256.ofNat b).val = (0 : Fin UInt256.size)) = _
    congr 1
    apply propext
    rw [Fin.ext_iff, val_ofNat]
    exact Iff.rfl
  rw [hb]
  by_cases h : b % 2 ^ 256 = 0
  · simp only [h, decide_true, ite_true]; rfl
  · simp only [h, decide_false, ite_false, Bool.false_eq_true]
    apply ext'
    show (UInt256.ofNat a).val.val % (UInt256.ofNat b).val.val = _
    rw [val_ofNat, val_ofNat, val_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by decide)))]

/-- `eq0` of a literal: whether its value is zero. -/
theorem eq0_ofNat (c : Nat) : (UInt256.ofNat c).eq0 = decide (c % 2 ^ 256 = 0) := by
  show decide ((UInt256.ofNat c).val = (0 : Fin UInt256.size)) = _
  congr 1
  apply propext
  rw [Fin.ext_iff, val_ofNat]
  exact Iff.rfl

/-- `addmod(a, b, c)`: the sum is not reduced modulo `2 ^ 256` before `% c`; zero when `c = 0`. -/
@[simp] theorem addMod_ofNat (a b c : Nat) :
    (UInt256.ofNat a).addMod (UInt256.ofNat b) (UInt256.ofNat c)
      = if c % 2 ^ 256 = 0 then UInt256.ofNat 0
        else UInt256.ofNat ((a % 2 ^ 256 + b % 2 ^ 256) % (c % 2 ^ 256)) := by
  unfold UInt256.addMod
  rw [eq0_ofNat]
  by_cases h : c % 2 ^ 256 = 0
  · simp only [h, decide_true, ite_true]; rfl
  · simp only [h, decide_false, ite_false, Bool.false_eq_true]; rfl

/-- `mulmod(a, b, c)`: the product is not reduced modulo `2 ^ 256` before `% c`; zero when `c = 0`. -/
@[simp] theorem mulMod_ofNat (a b c : Nat) :
    (UInt256.ofNat a).mulMod (UInt256.ofNat b) (UInt256.ofNat c)
      = if c % 2 ^ 256 = 0 then UInt256.ofNat 0
        else UInt256.ofNat ((a % 2 ^ 256) * (b % 2 ^ 256) % (c % 2 ^ 256)) := by
  unfold UInt256.mulMod
  rw [eq0_ofNat]
  by_cases h : c % 2 ^ 256 = 0
  · simp only [h, decide_true, ite_true]; rfl
  · simp only [h, decide_false, ite_false, Bool.false_eq_true]; rfl

/-- EVMYulLean's square-and-multiply loop computes `a * c ^ n` modulo `2 ^ 256`. -/
theorem powAux_val (a c : UInt256) (n : Nat) :
    (powAux a c n).val.val = a.val.val * c.val.val ^ n % 2 ^ 256 := by
  have hmul : ∀ x y : UInt256, (x * y).val.val = x.val.val * y.val.val % 2 ^ 256 := fun _ _ => rfl
  induction n using Nat.strong_induction_on generalizing a c with
  | _ n ih =>
    match n with
    | 0 => rw [powAux, Nat.pow_zero, Nat.mul_one]; exact (Nat.mod_eq_of_lt a.val.isLt).symm
    | k + 1 =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by decide)
      rw [powAux]
      split
      · rename_i hodd
        rw [ih _ hlt, hmul, hmul]
        have hk : k + 1 = 2 * ((k + 1) / 2) + 1 := by
          have : (k + 1) % 2 = 1 := by simpa using hodd
          omega
        show _ ≡ _ [MOD 2 ^ 256]
        calc _ ≡ a.val.val * c.val.val * (c.val.val * c.val.val) ^ ((k + 1) / 2) [MOD 2 ^ 256] :=
              (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
          _ = a.val.val * c.val.val ^ (k + 1) := by
              conv => rhs; rw [hk]
              rw [Nat.pow_succ, Nat.pow_mul, ← Nat.pow_two]; ring
      · rename_i heven
        rw [ih _ hlt, hmul]
        have hk : k + 1 = 2 * ((k + 1) / 2) := by
          have : (k + 1) % 2 = 0 := by simp at heven; omega
          omega
        show _ ≡ _ [MOD 2 ^ 256]
        calc _ ≡ a.val.val * (c.val.val * c.val.val) ^ ((k + 1) / 2) [MOD 2 ^ 256] :=
              (Nat.ModEq.refl _).mul ((Nat.mod_modEq _ _).pow _)
          _ = a.val.val * c.val.val ^ (k + 1) := by
              conv => rhs; rw [hk]
              rw [Nat.pow_mul, ← Nat.pow_two]

@[simp] theorem exp_ofNat (a b : Nat) :
    (UInt256.ofNat a).exp (UInt256.ofNat b)
      = UInt256.ofNat ((a % 2 ^ 256) ^ (b % 2 ^ 256) % 2 ^ 256) := by
  apply ext'
  show (powAux ⟨1⟩ (UInt256.ofNat a) (UInt256.ofNat b).val.val).val.val = _
  rw [powAux_val, val_ofNat, val_ofNat, val_ofNat, Nat.mod_mod]
  show 1 * _ % _ = _
  rw [Nat.one_mul]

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
example : (UInt256.ofNat 6).mul (UInt256.ofNat 7) = UInt256.ofNat 42 := by simp
example : (UInt256.ofNat (2 ^ 255)).mul (UInt256.ofNat 2) = UInt256.ofNat 0 := by simp
example : (UInt256.ofNat (2 ^ 255 + 3)).mul (UInt256.ofNat 2) = UInt256.ofNat 6 := by simp
example : (UInt256.ofNat 7).div (UInt256.ofNat 2) = UInt256.ofNat 3 := by simp
example : (UInt256.ofNat 7).div (UInt256.ofNat 0) = UInt256.ofNat 0 := by simp
example : (UInt256.ofNat (2 ^ 256 + 8)).div (UInt256.ofNat 2) = UInt256.ofNat 4 := by simp
example : (UInt256.ofNat 7).mod (UInt256.ofNat 4) = UInt256.ofNat 3 := by simp
example : (UInt256.ofNat 7).mod (UInt256.ofNat 0) = UInt256.ofNat 0 := by simp
example : (UInt256.ofNat 7).mod (UInt256.ofNat (2 ^ 256)) = UInt256.ofNat 0 := by simp
example : (UInt256.ofNat 0b1100).xor (UInt256.ofNat 0b1010) = UInt256.ofNat 0b0110 := by simp
example : (UInt256.ofNat (2 ^ 256 - 1)).xor (UInt256.ofNat 0xff) = UInt256.ofNat (2 ^ 256 - 256) := by simp
example : (UInt256.ofNat 31).byteAt (UInt256.ofNat 0x1234) = UInt256.ofNat 0x34 := by simp
example : (UInt256.ofNat 30).byteAt (UInt256.ofNat 0x1234) = UInt256.ofNat 0x12 := by simp
example : (UInt256.ofNat 0).byteAt (UInt256.ofNat (0xab * 2 ^ 248 + 0xcd)) = UInt256.ofNat 0xab := by simp
example : (UInt256.ofNat 32).byteAt (UInt256.ofNat (2 ^ 256 - 1)) = UInt256.ofNat 0 := by simp
example : (UInt256.ofNat 10).exp (UInt256.ofNat 18) = UInt256.ofNat (10 ^ 18) := by simp
example : (UInt256.ofNat 3).exp (UInt256.ofNat 0) = UInt256.ofNat 1 := by simp
example : (UInt256.ofNat 0).exp (UInt256.ofNat 0) = UInt256.ofNat 1 := by simp
example : (UInt256.ofNat 2).exp (UInt256.ofNat 255) = UInt256.ofNat (2 ^ 255) := by simp
example : (UInt256.ofNat 2).exp (UInt256.ofNat 256) = UInt256.ofNat 0 := by simp
example : (UInt256.ofNat 3).exp (UInt256.ofNat 200) = UInt256.ofNat (3 ^ 200 % 2 ^ 256) := by simp
example : (UInt256.ofNat 5).addMod (UInt256.ofNat 4) (UInt256.ofNat 7) = UInt256.ofNat 2 := by simp
example : (UInt256.ofNat (2 ^ 256 - 1)).addMod (UInt256.ofNat 2) (UInt256.ofNat 7)
    = UInt256.ofNat ((2 ^ 256 + 1) % 7) := by simp
example : (UInt256.ofNat 5).addMod (UInt256.ofNat 4) (UInt256.ofNat 0) = UInt256.ofNat 0 := by simp
example : (UInt256.ofNat 5).mulMod (UInt256.ofNat 4) (UInt256.ofNat 7) = UInt256.ofNat 6 := by simp
example : (UInt256.ofNat (2 ^ 256 - 1)).mulMod (UInt256.ofNat (2 ^ 256 - 1)) (UInt256.ofNat 7)
    = UInt256.ofNat ((2 ^ 256 - 1) * (2 ^ 256 - 1) % 7) := by simp
example : (UInt256.ofNat 5).mulMod (UInt256.ofNat 4) (UInt256.ofNat 0) = UInt256.ofNat 0 := by simp

end Ratsol.UInt256
