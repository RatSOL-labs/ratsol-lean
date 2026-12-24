import Ratsol.Layout.Mapping

/-!
# Sums over a mapping

Solidity cannot iterate over a mapping, so a contract does not store the sum of its values, yet
properties such as "the total supply is the sum of the balances" are about that sum. A
specification states them with `mappingSum`: the sum of `m[a]` over every address `a`, for the
mapping `m` at slot `p`. It is a function of the storage, not a variable the contract updates, and it
is a natural number: it does not wrap around, so it can exceed `2 ^ 256 - 1`.

`mappingSum w p` reads storage through `w`, the number in each slot (`Ratsol.Spec.slotWord σ` for a
storage `σ`), so that the lemmas here hold for any reading of storage. They are about what a call
does to the sum:

- `mappingSum_congr`: if no value of the mapping changes, the sum does not;
- `mappingSum_update`: if only `m[k]` changes, the sum changes by as much as `m[k]` does;
- `le_mappingSum`: each value is at most the sum;
- `mappingSum_eq_zero` and `mappingSum_eq_single`: the sum when no value, or one value, is non-zero,
  as after a constructor that writes one entry.

The sum runs over the addresses in order (`sumBelow`). The lemmas are proved by induction on the
number of addresses, so neither the kernel nor `simp` ever unfolds `2 ^ 160` terms.
-/

namespace Ratsol.Ghost

open EvmYul Ratsol.Layout

/-- `f 0 + f 1 + … + f (n - 1)`. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBelow f n + f n

theorem sumBelow_congr {f g : Nat → Nat} {n : Nat} (h : ∀ a, a < n → f a = g a) :
    sumBelow f n = sumBelow g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumBelow]
    rw [ih fun a ha => h a (by omega), h n (by omega)]

/-- If `g` differs from `f` only at `k < n`, the sums differ by as much as the values at `k`. -/
theorem sumBelow_update {f g : Nat → Nat} {n k : Nat} (hk : k < n)
    (h : ∀ a, a < n → a ≠ k → g a = f a) : sumBelow g n + f k = sumBelow f n + g k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumBelow]
    by_cases hkn : k = n
    · subst hkn
      rw [sumBelow_congr fun a ha => h a (by omega) (by omega)]
      omega
    · have := ih (by omega) fun a ha hak => h a (by omega) hak
      rw [h n (by omega) (Ne.symm hkn)]
      omega

theorem le_sumBelow {f : Nat → Nat} {n k : Nat} (hk : k < n) : f k ≤ sumBelow f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumBelow]
    by_cases hkn : k = n
    · subst hkn; omega
    · have := ih (by omega); omega

/-- The value of `m[a]`, for the mapping `m` at slot `p` and storage read by `w`. -/
abbrev entry (w : UInt256 → Nat) (p a : Nat) : Nat := w (mappingSlot (.ofNat p) (.ofNat a))

/-- The sum of `m[a]` over every address `a`, for the mapping `m` at slot `p` and storage read by
    `w`. -/
def mappingSum (w : UInt256 → Nat) (p : Nat) : Nat := sumBelow (entry w p) (2 ^ 160)

/-- The sum does not change if no value of the mapping does. -/
theorem mappingSum_congr {w w' : UInt256 → Nat} {p : Nat}
    (h : ∀ a, a < 2 ^ 160 → entry w' p a = entry w p a) : mappingSum w' p = mappingSum w p :=
  sumBelow_congr h

/-- If only `m[k]` changes, the sum changes by as much as `m[k]` does. -/
theorem mappingSum_update {w w' : UInt256 → Nat} {p k : Nat} (hk : k < 2 ^ 160)
    (h : ∀ a, a < 2 ^ 160 → a ≠ k → entry w' p a = entry w p a) :
    mappingSum w' p + entry w p k = mappingSum w p + entry w' p k :=
  sumBelow_update hk h

/-- Each value of the mapping is at most the sum. -/
theorem le_mappingSum (w : UInt256 → Nat) (p : Nat) {k : Nat} (hk : k < 2 ^ 160) :
    entry w p k ≤ mappingSum w p :=
  le_sumBelow hk

/-- The sum is 0 when every value is. -/
theorem mappingSum_eq_zero {w : UInt256 → Nat} {p : Nat} (h : ∀ a, a < 2 ^ 160 → entry w p a = 0) :
    mappingSum w p = 0 := by
  have : mappingSum w p = mappingSum (fun _ => 0) p := sumBelow_congr h
  rw [this, mappingSum]
  clear this h
  induction 2 ^ 160 with
  | zero => rfl
  | succ n ih => simp only [sumBelow, ih]; rfl

/-- The sum is `m[k]` when every other value is 0. -/
theorem mappingSum_eq_single {w : UInt256 → Nat} {p k : Nat} (hk : k < 2 ^ 160)
    (h : ∀ a, a < 2 ^ 160 → a ≠ k → entry w p a = 0) : mappingSum w p = entry w p k := by
  have hz := mappingSum_eq_zero (w := fun _ => 0) (p := p) fun _ _ => rfl
  have := mappingSum_update (w := fun _ => 0) (w' := w) (p := p) hk h
  simp only [entry] at hz this ⊢
  omega

end Ratsol.Ghost
