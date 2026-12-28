import Ratsol.VC.Omega

/-!
# `vc_omega` tests

Each goal needs a bound that it does not state: of a word, an address or a storage slot.
-/

namespace RatsolTest.VC

open EvmYul Ratsol.Spec

example (x : UInt256) : x.toNat % 2 ^ 256 = x.toNat := by vc_omega

example (x : UInt256) : x.val.val + 1 ≤ 2 ^ 256 := by vc_omega

example (a : AccountAddress) : a.val < 2 ^ 256 := by vc_omega

-- an address whose type is written out
example (a : Fin AccountAddress.size) : a.val < 2 ^ 160 := by vc_omega

-- any `Fin n` with a numeral `n`
example (i : Fin 7) : i.val ≤ 6 := by vc_omega

example (σ : Storage) (k : UInt256) : slotWord σ k ≤ 2 ^ 256 - 1 := by vc_omega

-- an atom that only a hypothesis mentions
example (x : UInt256) (n : Nat) (h : n = x.toNat + 1) : n ≤ 2 ^ 256 := by vc_omega

-- an atom under a negation in the goal
example (a : AccountAddress) (b : Nat) (hb : 2 ^ 160 ≤ b) : ¬ a.val = b := by vc_omega

-- as the discharger of a `simp` rewrite, which runs at reducible transparency: the bound of an
-- address still comes from its type
example (a : AccountAddress) (f : Nat → Nat) (h : ∀ x, x < 2 ^ 160 → f x = 0) : f a.val = 0 := by
  simp (disch := vc_omega) only [h]

-- a signed value and a sign extension, by the sign: `-1` is the greatest `int24` number
example (x : Nat) (hx : x < 2 ^ 24) (h : Ratsol.Math.signedValue 24 x = -1) : x = 2 ^ 24 - 1 := by
  vc_omega
example (x : Nat) (hx : x < 2 ^ 24) : Ratsol.Abi.signExtend 24 x % 2 ^ 24 = x := by vc_omega

-- the same number written in two ways, in each part of a conjunction, and a hypothesis that has
-- nothing to do with it
example (w y v : Nat) (hy : y < 2 ^ 24) (_hv : v < 2 ^ 256) :
    Ratsol.Math.signedValue 24 ((w / 2 ^ 24 * 2 ^ 24 + y) % 2 ^ 24) = Ratsol.Math.signedValue 24 y ∧
      Ratsol.Math.signedValue 24 ((w / 2 ^ 24 * 2 ^ 24 + y) / 2 ^ 24 % 2 ^ 24)
        = Ratsol.Math.signedValue 24 (w / 2 ^ 24 % 2 ^ 24) := by
  vc_omega

-- the order of the numbers is not that of the signed values
example (x y : Nat) : (x < y → Ratsol.Math.signedValue 24 x < Ratsol.Math.signedValue 24 y) ∨ True := by
  fail_if_success (left; vc_omega)
  right; trivial

-- a false claim fails
example (x : UInt256) : x.toNat < 2 ^ 255 ∨ True := by
  fail_if_success (left; vc_omega)
  right; trivial

-- an atom without a bound gets none
example (f : Nat → Nat) : f 0 < 2 ^ 256 ∨ True := by
  fail_if_success (left; vc_omega)
  right; trivial

-- a product, a quotient and a remainder by a variable: the code's on numbers is the specification's
-- on integers, whatever the order of the factors
example (x y d : Nat) (h : 5 < (x : Int) * y / d) : 5 < x * y / d := by vc_omega
example (x y d : Nat) (h : 5 < (y : Int) * x / d) : 5 < x * y / d := by vc_omega
example (x y d : Nat) (h : (x : Int) * y % d = 0) : x * y % d = 0 := by vc_omega
example (x s t : Nat) (h : 5 < (x : Int) * (s + 1) / (t + 1)) : 5 < x * (s + 1) / (t + 1) := by
  vc_omega

-- their bounds
example (x y d : Nat) : 0 ≤ (x : Int) * y / d ∨ x * y / d = 7 := by vc_omega
example (x d : Nat) (h : x < 2 ^ 256) : x / d < 2 ^ 256 := by vc_omega
example (x d : Nat) (h : d ≠ 0) : x % d < d := by vc_omega

-- also of a term that only the specification writes, on integers
example (x y d : Nat) : 0 ≤ (x : Int) * y / d := by vc_omega
example (x y d : Nat) : (x : Int) * y / d ≤ x * y := by vc_omega
example (x s t : Nat) : 0 ≤ (x : Int) * (s + 1) % (t + 1) := by vc_omega

-- but not of a number that can be negative
example (x : Int) (y : Nat) : 0 ≤ x * y ∨ True := by
  fail_if_success (left; vc_omega)
  right; trivial

-- a product of sums is multiplied out
example (r a : Nat) (h : r * r = a) (h0 : 0 < r) : ((r : Int) - 1) * (r - 1) < a := by vc_omega
example (x y : Nat) (h : x * (y + 1) = 9) : x * y + x = 9 := by vc_omega

-- a root is known by the squares around it, on numbers and on integers
example (a : Nat) : a.sqrt * a.sqrt ≤ a := by vc_omega
example (a : Nat) : (a : Int) < (a.sqrt + 1) * (a.sqrt + 1) := by vc_omega
example (x y : Nat) : (x * y).sqrt * (x * y).sqrt ≤ y * x := by vc_omega
example (a : Nat) (h : a < 2 ^ 256) : a.sqrt + 1 < 2 ^ 256 := by vc_omega
example (a : Nat) : a < a.sqrt * a.sqrt + 2 * a.sqrt ∨ True := by
  fail_if_success (left; vc_omega)
  right; trivial

-- a logarithm is known by the powers of two around it, on numbers and on integers
example (a : Nat) (h : a ≠ 0) : 2 ^ a.log2 ≤ a := by vc_omega
example (a : Nat) (h : a ≠ 0) : (2 : Int) ^ (a.log2 : Int).toNat ≤ a := by vc_omega
example (a : Nat) : (a : Int) < 2 ^ ((a.log2 : Int) + 1).toNat := by vc_omega
example (a : Nat) (h : a < 2 ^ 256) : a.log2 < 256 := by vc_omega
example (a : Nat) : 2 ^ a.log2 ≤ a ∨ True := by
  fail_if_success (left; vc_omega) -- not for 0
  right; trivial

-- a power on integers, as `**` in a specification, is the power on numbers
example (a : Nat) (h : (a : Int) < 10 ^ (18 : Int).toNat) : a < 10 ^ 18 := by vc_omega
example (x y : Nat) (h : (x : Int) ^ (y : Int).toNat = 7) : x ^ y = 7 := by vc_omega
example (x y : Nat) (h : 5 < (x : Int) * 10 ^ (y : Int).toNat) : 5 < 10 ^ y * x := by vc_omega
example (x : Nat) : 0 < (2 : Int) ^ (x : Int).toNat := by vc_omega
example (x : Nat) (h : 0 < x) : 2 ^ x = 2 * 2 ^ (x - 1) := by vc_omega

example (x : Nat) (h : ¬255 < x) : 2 ^ x % 2 ^ 256 = 2 ^ x := by vc_omega
example (x : Nat) (h : 255 < x) : (2 : Int) ^ x > 2 ^ 256 - 1 := by vc_omega

-- `simp` marks the numerals that its cast lemmas write
example (x : Nat) (h : ((2 : Nat) : Int) ^ x ≤ 8) : 2 ^ x ≤ 8 := by
  simp only [Nat.cast_ofNat] at h
  vc_omega

-- different quotients stay different
example (x y d : Nat) : x * y / d = x * d / y ∨ True := by
  fail_if_success (left; vc_omega)
  right; trivial

-- One field of a word is a multiple of another one. `omega` alone does not end on these.
example (s v : Nat) (_h : ((s / 2 ^ 128 : Nat) : Int) = ((s % 2 ^ 128 : Nat) : Int) * 2)
    (h1 : ¬(v : Int) = 0) (h2 : v = 0) : False := by vc_omega
example (s : Nat) (hs : s < 2 ^ 256) (h : s % 2 ^ 128 * 3 = s / 2 ^ 128 % 2 ^ 128) :
    s / 2 ^ 128 = s % 2 ^ 128 * 3 := by vc_omega
example (s : Nat) (hs : s < 2 ^ 256) (h : s / 2 ^ 128 = s % 2 ^ 128 + s % 2 ^ 128) :
    s % 2 ^ 128 < 2 ^ 127 := by vc_omega
-- as two inequalities
example (s : Nat) (hs : s < 2 ^ 256) (h : s % 2 ^ 128 * 2 ≤ s / 2 ^ 128)
    (h' : s / 2 ^ 128 ≤ s % 2 ^ 128 * 2) : s % 2 ^ 128 < 2 ^ 127 := by vc_omega
-- two multiples of one field
example (s : Nat)
    (h : s / 2 ^ 64 % 2 ^ 64 = s % 2 ^ 64 * 2 ∧ s / 2 ^ 128 = s % 2 ^ 64 * 3) :
    s / 2 ^ 64 % 2 ^ 64 + s % 2 ^ 64 = s / 2 ^ 128 := by vc_omega
-- the field inside a product of variables is still the same atom
example (s x : Nat) (_h : s / 2 ^ 128 = s % 2 ^ 128 * 2) (hx : s % 2 ^ 128 * x < 5) :
    x * (s % 2 ^ 128) < 5 := by vc_omega
-- a variable that another hypothesis makes equal to the field
example (s x : Nat) (hx : x = s % 2 ^ 128) (h : s / 2 ^ 128 = x * 2) (hs : s < 2 ^ 256) :
    x < 2 ^ 127 := by vc_omega
-- signed fields: each value is given by its field in a case of its sign
example (s : Nat) (hs : s < 2 ^ 256)
    (h : Ratsol.Math.signedValue 128 (s / 2 ^ 128) = Ratsol.Math.signedValue 128 (s % 2 ^ 128) * 2) :
    Ratsol.Math.signedValue 128 (s % 2 ^ 128) < 2 ^ 126 := by vc_omega
-- two fields read from the lower half of the word: needs `s / 2 ^ 64 / 2 ^ 64 = s / 2 ^ 128`
example (s y : Nat) (hy : y = s % 2 ^ 128) (h : s / 2 ^ 64 % 2 ^ 64 = s % 2 ^ 64 * 2) :
    y / 2 ^ 64 = y % 2 ^ 64 * 2 := by vc_omega
example (s : Nat) (y : Int) (hy : y = (s : Int) % 2 ^ 128)
    (h : (s : Int) / 2 ^ 64 % 2 ^ 64 = (s : Int) % 2 ^ 64 * 2) :
    y / 2 ^ 64 = y % 2 ^ 64 * 2 := by vc_omega
-- fields of a sum are for `readMod`: `vc_omega` does not prove this, but it ends
example (s x : Nat) (_h : s / 2 ^ 64 % 2 ^ 64 = s % 2 ^ 64 * 2) :
    (x * 2 ^ 128 + s % 2 ^ 128) / 2 ^ 64 % 2 ^ 64 = (x * 2 ^ 128 + s % 2 ^ 128) % 2 ^ 64 * 2
      ∨ True := by
  fail_if_success (left; vc_omega)
  right; trivial
-- what does not follow is not proved
example (s : Nat) (_h : s / 2 ^ 128 = s % 2 ^ 128 * 2) : s % 2 ^ 128 = 0 ∨ True := by
  fail_if_success (left; vc_omega)
  right; trivial

-- An `int128` written at byte 1 of a word and read back is the difference that was written. The kernel
-- must not unfold `signedValue 128` here: it would compare a symbolic number with `2 ^ 127` by
-- counting, and never end.
example (w x : Nat) (hw : w < 2 ^ 256) (hx : x < 2 ^ 128)
    (h1 : -2 ^ 127 ≤ Ratsol.Math.signedValue 128 (w / 256 % 340282366920938463463374607431768211456)
      - Ratsol.Math.signedValue 128 x)
    (h2 : Ratsol.Math.signedValue 128 (w / 256 % 340282366920938463463374607431768211456)
      - Ratsol.Math.signedValue 128 x < 2 ^ 127) :
    Ratsol.Math.signedValue 128
      ((w / 2 ^ 136 * 2 ^ 136 +
        ((Ratsol.Abi.signExtend 128 (w / 256 % 340282366920938463463374607431768211456) +
          (2 ^ 256 - Ratsol.Abi.signExtend 128 x)) * 256 % 2 ^ 256 / 256
          % 340282366920938463463374607431768211456 * 256 + w % 256)) /
        256 % 340282366920938463463374607431768211456)
    = Ratsol.Math.signedValue 128 (w / 256 % 340282366920938463463374607431768211456)
      - Ratsol.Math.signedValue 128 x := by
  vc_omega

-- the lemmas a tactic uses to make words and slots arithmetic
example (x : UInt256) : ∃ v, v < 2 ^ 256 ∧ x = UInt256.ofNat v := Ratsol.UInt256.exists_ofNat x

example {τ} (acc : Account τ) (k v : UInt256) : slotWord (acc.updateStorage k v).storage k = v.toNat := by
  simp [slotWord_updateStorage]

example {τ} (acc : Account τ) (k k' v : UInt256) (h : k' ≠ k) :
    slotWord (acc.updateStorage k v).storage k' = slotWord acc.storage k' := by
  simp [slotWord_updateStorage, h]

end RatsolTest.VC
