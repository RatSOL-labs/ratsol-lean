import Ratsol.Math.Log2
import Ratsol.Yul.UInt256

/-!
# `vc_simp` on OpenZeppelin's `log2`

`Math.log2(a)` of OpenZeppelin Contracts 5.7 has no branch and no loop. It finds the bits of the
result from the highest, each by a comparison of `a`, shifted right by the bits found so far, and
reads the last two from a table:

```
let r7 := shl(7, gt(a, 0xffffffffffffffffffffffffffffffff))
let r6 := or(r7, shl(6, gt(shr(r7, a), 0xffffffffffffffff)))
...
let r2 := or(r3, shl(2, gt(shr(r3, a), 0x0f)))
let r := or(r2, byte(shr(r2, a), shl(128, 0x0101020202020303030303030303)))
```

`solc` writes it into the caller when it is called once, and as a function `fun_log2` otherwise, so
there is no definition in the contract's function table to rely on, as there is for `sqrt`
(`Ratsol.VC.Sqrt`). None is needed: symbolic execution runs both forms, and each line above is a
word that a lemma of this module rewrites: `log2_6` the first two together, `log2_5` to `log2_2` the
next four, to the bits of the logarithm found so far (`Ratsol.Math.logTop`), and `log2_table` the
last to the logarithm itself. They are ordinary rewrites of words, true whatever code computes them.

The lemmas are stated for the words as `vc_simp` leaves them: `gt` as an `if` on numbers, `shr` as a
quotient, and `2 ^ 256` as a literal.
-/

namespace Ratsol.VC

open EvmYul Ratsol.Math

/-- `2 ^ 256`, as the literal `vc_simp` leaves. -/
local notation "N" => 115792089237316195423570985008687907853269984665640564039457584007913129639936

/-- The bits found so far are a small number: the shift by them is not a shift by 256 or more. -/
theorem logTop_ge (a k : Nat) : (256 ≤ logTop a k) = False :=
  eq_false (Nat.not_le_of_lt (logTop_lt a k))

theorem logTop_mod (a k : Nat) : logTop a k % N = logTop a k :=
  Nat.mod_eq_of_lt (Nat.lt_trans (logTop_lt a k) (by decide))

/-- `shl(7, gt(a, 2 ^ 128 - 1))`. Not a rewrite of `vc_simp`: other code may compute this word too, and
    `vc_simp` leaves its `if` as it is. -/
theorem log2_first {a : Nat} [Decidable (340282366920938463463374607431768211455 < a)] (ha : a < N) :
    (if 340282366920938463463374607431768211455 < a then UInt256.ofNat 1 else .ofNat 0).shiftLeft (.ofNat 7)
      = .ofNat (logTop a 7) := by
  rw [← logTop_first (a := a) (by omega)]
  split
  · rw [ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right (by omega)]; rfl

/-- `or(r, shl(k, gt(shr(r, a), 2 ^ 2 ^ k - 1)))`, with the bits above bit `k` in `r`. -/
theorem log2_step {a k c : Nat} [Decidable (c < a / 2 ^ logTop a (k + 1) % N)] (ha : a < N)
    (hk : k < 7) (hc : c + 1 = 2 ^ 2 ^ k) :
    (UInt256.ofNat (logTop a (k + 1))).lor ((if c < a / 2 ^ logTop a (k + 1) % N
      then UInt256.ofNat 1 else .ofNat 0).shiftLeft (.ofNat k)) = .ofNat (logTop a k) := by
  have hshift : ∀ k < 7, (UInt256.ofNat 1).shiftLeft (.ofNat k) = .ofNat (2 ^ k)
      ∧ (UInt256.ofNat 0).shiftLeft (.ofNat k) = .ofNat 0 ∧ 2 ^ k < N := by decide +kernel
  obtain ⟨h1, h0, hlt⟩ := hshift k hk
  have hq : a / 2 ^ logTop a (k + 1) % N = a / 2 ^ logTop a (k + 1) :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)
  rw [← logTop_step hk (a := a) (by omega)]
  simp only [hq]
  split
  · rw [h1, ite_eq_left (by omega), Ratsol.UInt256.lor_ofNat,
      Nat.mod_eq_of_lt (a := 2 ^ k) (by omega)]
    exact congrArg (fun t => UInt256.ofNat (t ||| _)) (logTop_mod a (k + 1))
  · rw [h0, ite_eq_right (by omega), Ratsol.UInt256.lor_ofNat]
    exact congrArg (fun t => UInt256.ofNat (t ||| _)) (logTop_mod a (k + 1))

/-- The first two lines, `or(r7, shl(6, gt(shr(r7, a), 2 ^ 64 - 1)))` with `r7` as `log2_first` has it.
    `x` is the number of the word `a`. -/
theorem log2_6 {x a : Nat} [Decidable (340282366920938463463374607431768211455 < a)] (hx : x % N = a) :
    ((if 340282366920938463463374607431768211455 < a then UInt256.ofNat 1 else .ofNat 0).shiftLeft
        (.ofNat 7)).lor
      ((((UInt256.ofNat x).shiftRight
          ((if 340282366920938463463374607431768211455 < a then UInt256.ofNat 1
            else .ofNat 0).shiftLeft (.ofNat 7))).gt (.ofNat 18446744073709551615)).shiftLeft (.ofNat 6))
      = .ofNat (logTop a 6) := by
  have ha : a < N := hx ▸ Nat.mod_lt _ (by decide)
  have hge : ¬256 ≤ logTop a 7 := Nat.not_le_of_lt (logTop_lt a 7)
  rw [log2_first ha, Ratsol.UInt256.shiftRight_ofNat]
  simp only [show logTop a 7 % 2 ^ 256 = logTop a 7 from logTop_mod a 7,
    show x % 2 ^ 256 = a from hx, ite_eq_right hge, Nat.shiftRight_eq_div_pow,
    Ratsol.UInt256.gt_ofNat]
  exact log2_step ha (by decide) (by decide)

theorem log2_5 {a : Nat} [Decidable (4294967295 < a / 2 ^ logTop a 6 % N)] (ha : a < N) :
    (UInt256.ofNat (logTop a 6)).lor ((if 4294967295 < a / 2 ^ logTop a 6 % N
      then UInt256.ofNat 1 else .ofNat 0).shiftLeft (.ofNat 5)) = .ofNat (logTop a 5) :=
  log2_step ha (by decide) (by decide)

theorem log2_4 {a : Nat} [Decidable (65535 < a / 2 ^ logTop a 5 % N)] (ha : a < N) :
    (UInt256.ofNat (logTop a 5)).lor ((if 65535 < a / 2 ^ logTop a 5 % N
      then UInt256.ofNat 1 else .ofNat 0).shiftLeft (.ofNat 4)) = .ofNat (logTop a 4) :=
  log2_step ha (by decide) (by decide)

theorem log2_3 {a : Nat} [Decidable (255 < a / 2 ^ logTop a 4 % N)] (ha : a < N) :
    (UInt256.ofNat (logTop a 4)).lor ((if 255 < a / 2 ^ logTop a 4 % N
      then UInt256.ofNat 1 else .ofNat 0).shiftLeft (.ofNat 3)) = .ofNat (logTop a 3) :=
  log2_step ha (by decide) (by decide)

theorem log2_2 {a : Nat} [Decidable (15 < a / 2 ^ logTop a 3 % N)] (ha : a < N) :
    (UInt256.ofNat (logTop a 3)).lor ((if 15 < a / 2 ^ logTop a 3 % N
      then UInt256.ofNat 1 else .ofNat 0).shiftLeft (.ofNat 2)) = .ofNat (logTop a 2) :=
  log2_step ha (by decide) (by decide)

/-- The table: byte `v` is the logarithm of `v`, for `v` below 16. -/
theorem log2_table_eq : ∀ v < 16, 6928917744019834342450304135053993530982274426945361611473370484834304 / 2 ^ ((31 - v) * 8) % 256
    = v.log2 := by decide +kernel

/-- `or(r, byte(shr(r, a), table))`, with all bits but the last two in `r`: the logarithm. -/
theorem log2_table {a : Nat} [Decidable (31 < a / 2 ^ logTop a 2 % N)] (ha : a < N) :
    (UInt256.ofNat (logTop a 2)).lor (if 31 < a / 2 ^ logTop a 2 % N then UInt256.ofNat 0
      else .ofNat (6928917744019834342450304135053993530982274426945361611473370484834304
        / 2 ^ ((31 - a / 2 ^ logTop a 2 % N) * 8) % 256)) = .ofNat a.log2 := by
  have hv := div_logTop_lt (a := a) (by omega)
  have hq : a / 2 ^ logTop a 2 % N = a / 2 ^ logTop a 2 := Nat.mod_eq_of_lt (by omega)
  have hl : (a / 2 ^ logTop a 2).log2 < 2 ^ 256 :=
    Nat.lt_of_le_of_lt (Nat.log2_le_self _) (by omega)
  simp only [hq]
  rw [ite_eq_right (by omega), log2_table_eq _ hv, Ratsol.UInt256.lor_ofNat, Nat.mod_eq_of_lt hl]
  refine Eq.trans ?_ (congrArg UInt256.ofNat (logTop_last (a := a) (by omega)))
  exact congrArg (fun t => UInt256.ofNat (t ||| _)) (logTop_mod a 2)

end Ratsol.VC
