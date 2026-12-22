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

-- a false claim fails
example (x : UInt256) : x.toNat < 2 ^ 255 ∨ True := by
  fail_if_success (left; vc_omega)
  right; trivial

-- an atom without a bound gets none
example (f : Nat → Nat) : f 0 < 2 ^ 256 ∨ True := by
  fail_if_success (left; vc_omega)
  right; trivial

-- the lemmas a tactic uses to make words and slots arithmetic
example (x : UInt256) : ∃ v, v < 2 ^ 256 ∧ x = UInt256.ofNat v := Ratsol.UInt256.exists_ofNat x

example {τ} (acc : Account τ) (k v : UInt256) : slotWord (acc.updateStorage k v).storage k = v.toNat := by
  simp [slotWord_updateStorage]

example {τ} (acc : Account τ) (k k' v : UInt256) (h : k' ≠ k) :
    slotWord (acc.updateStorage k v).storage k' = slotWord acc.storage k' := by
  simp [slotWord_updateStorage, h]

end RatsolTest.VC
