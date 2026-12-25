import RatsolTest.Listing.Spec
import Ratsol.VC.Prove

/-!
# Listing example: the mutants do not meet the specification

- `mutantRaiseWraps`: in `ListingTruncatedPrice`, no `raise` by the seller reverts, even if the sum
  does not fit in a `uint96`, so `listingTruncatedPrice_fails`.
- `mutantDescribeTag`: in `ListingWrongTag`, `describe` sets the tag to the first four bytes of the
  terms, whatever tag it is given, so `listingWrongTag_fails`.
-/

namespace RatsolTest.Listing

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Yul Ratsol.Layout Ratsol.Spec

/-- In the mutant, no `raise` by the seller reverts, whether or not the new price fits. -/
theorem mutantRaiseWraps (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 96)
    (hseller : caller.val = sellerIn σ) :
    callReverted (call listingTruncatedPriceCode σ caller ⟨0⟩ selRaise [x]) = false := by
  vc_prove

#assert_proved mutantRaiseWraps

/-- With the price at `2 ^ 96 - 1`, the specification asks `raise(1)` to revert. -/
theorem listingTruncatedPrice_fails : ¬ Meets interface listingTruncatedPriceCode listingSpec := by
  refine not_meets_of_translate (listingSpec_translate listingTruncatedPriceCode)
    (t := ("raise(uint96)", raiseStatement listingTruncatedPriceCode)) (by simp) fun h => ?_
  obtain ⟨σ, h0⟩ : ∃ σ : Storage, slotWord σ (.ofNat 0) = (2 ^ 96 - 1) * 2 ^ 160 :=
    ⟨(∅ : Storage).insert (.ofNat 0) (.ofNat ((2 ^ 96 - 1) * 2 ^ 160)), by
      simp [slotWord, RBTree.RBMap.find?_insert]⟩
  have hseller : sellerIn σ = 0 := by rw [sellerIn, h0]; decide
  have hprice : priceIn σ = 2 ^ 96 - 1 := by rw [priceIn, h0]; decide
  have hr := (h σ 0 ⟨0⟩ 1 (by decide)).1 (Or.inr (by rw [hprice]; decide))
  rw [mutantRaiseWraps σ 0 1 (by decide) (by rw [hseller]; rfl)] at hr
  exact Bool.false_ne_true hr

#assert_proved listingTruncatedPrice_fails

set_option maxHeartbeats 1000000 in
/-- `describe` by the seller sets the tag to the first four bytes of the terms in the mutant. -/
theorem mutantDescribeTag (σ : Storage) (caller : AccountAddress) (t x : Nat) (ht : t < 2 ^ 32)
    (hx : x < 2 ^ 256) (hseller : caller.val = sellerIn σ) :
    (slotAfter (.ofNat 1) (call listingWrongTagCode σ caller ⟨0⟩ selDescribe
      [2 ^ 224 * t, 2 ^ 0 * x])).map (fun w => w.toNat / 2 ^ 72 % 2 ^ 32) = some (x / 2 ^ 224) := by
  vc_prove

#assert_proved mutantDescribeTag

/-- With terms whose first bytes are 0, the specification asks for the tag 1 it is given. -/
theorem listingWrongTag_fails : ¬ Meets interface listingWrongTagCode listingSpec := by
  refine not_meets_of_translate (listingSpec_translate listingWrongTagCode)
    (t := ("describe(bytes4,bytes32)", describeStatement listingWrongTagCode)) (by simp) fun h => ?_
  have hseller : sellerIn ∅ = 0 := by decide
  obtain ⟨σ', hσ', ⟨htag, -⟩, -⟩ := (h ∅ 0 ⟨0⟩ 1 (by decide) 2 (by decide)).2 (by
    rintro (h | h)
    · exact h rfl
    · exact h (by rw [hseller]; rfl))
  have hm := mutantDescribeTag ∅ 0 1 2 (by decide) (by decide) (by rw [hseller]; rfl)
  rw [slotAfter, hσ'] at hm
  have hm : tagIn σ' = 0 := Option.some.inj hm
  rw [hm] at htag
  exact absurd htag (by decide)

#assert_proved listingWrongTag_fails

end RatsolTest.Listing
