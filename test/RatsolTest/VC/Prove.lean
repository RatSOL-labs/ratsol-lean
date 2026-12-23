import Ratsol.VC.Prove

/-!
# The steps of `vc_prove` that prepare a theorem

`vc_prove` itself is tested by the theorems of the examples it proves. These are the steps before
`vc_loop`: a word variable becomes a number with its bound, a `Bool` variable is split into its two
values, and a hypothesis `a ≠ b` is also given as `b ≠ a`.
-/

namespace RatsolTest.VC

-- a word variable becomes a number of the same name, below `2 ^ 256`
example (v : EvmYul.UInt256) : (EvmYul.UInt256.ofNat v.toNat) = v := by
  vc_words_ofNat
  have : v < 2 ^ 256 := hv
  exact Ratsol.UInt256.ofNat_toNat _

-- a variable that `intros` made inaccessible gets a bound named after it
example : ∀ x : EvmYul.UInt256, x = x := by
  intros
  vc_words_ofNat
  have : _ < 2 ^ 256 := hx
  rfl

-- a `Bool` variable is split, so `f.toNat` is a number in each case
example (f g : Bool) : f.toNat + g.toNat ≤ 2 := by
  vc_cases_bools
  all_goals decide

-- `a ≠ b` is also given as `b ≠ a`
example (a b : Nat) (h : a ≠ b) : ¬b = a := by
  vc_ne_symm
  exact h_symm

end RatsolTest.VC
