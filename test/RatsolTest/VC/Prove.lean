import Ratsol.VC.Prove

/-!
# The steps of `vc_prove` that prepare a theorem

`vc_prove` itself is tested by the theorems of the examples it proves. These are the steps before
`vc_loop`: a word variable becomes a number with its bound, a `Bool` variable is split into its two
values, a hypothesis `a ≠ b` is also given as `b ≠ a`, calldata of at least 4 bytes gets the
selector the dispatcher reads from it, and a packed field write is unfolded into arithmetic.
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

-- calldata of at least 4 bytes: the selector the dispatcher reads is `selectorOf cd`
example (cd : ByteArray) (h : 4 ≤ cd.size) : True := by
  vc_calldata_selectors
  have : _ = EvmYul.UInt256.ofNat (Ratsol.Abi.selectorOf cd) := cd_selector
  trivial

-- not for calldata that may be shorter
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
example (cd : ByteArray) : True := by
  vc_calldata_selectors
  fail_if_success have := cd_selector
  trivial

-- a field write is unfolded into arithmetic: `low`, the low 16 bytes of a word, set to `x`
example (w x : Nat) (hx : x < 2 ^ 128) :
    w / 2 ^ 128 * 2 ^ 128 + x = (⟨0, 0, 16⟩ : Ratsol.Layout.Field).set w x := by
  vc_prove

end RatsolTest.VC
