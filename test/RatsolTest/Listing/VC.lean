import RatsolTest.Listing.Spec
import Ratsol.VC.Meets

/-!
# Listing example: the specification by symbolic execution

`listingCode` meets `Listing.spec` by `vc_meets` alone (`listing_meets`). The fields have widths from
one to 32 bytes and share slots, so every write keeps its neighbours with a mask; `extend` writes two
fields of slot 1 with one `sstore`, and `describe` writes a field in the middle of slot 1 and then
slot 2. A `bytes4` moves between the high end of its word and its field by a shift, and `solc` checks
that the 28 bytes after it are 0.

Controls: on each mutant, `vc_meets` leaves open one goal, in the function the mutant breaks.
-/

namespace RatsolTest.Listing

open Ratsol.Spec

set_option maxHeartbeats 4000000 in
/-- `listingCode` meets `Listing.spec`. -/
theorem listing_meets : Meets interface listingCode listingSpec := by
  vc_meets

#assert_proved listing_meets

/--
raise(uint96): when reverts_if holds, the call must revert; 1 goal left open:
-/
#guard_msgs (substring := true) in
set_option maxHeartbeats 4000000 in
example : Meets interface listingTruncatedPriceCode listingSpec := by
  vc_meets

/--
describe(bytes4,bytes32): when reverts_if does not hold, the call must end normally and ensures must hold; 1 goal left open:
-/
#guard_msgs (substring := true) in
set_option maxHeartbeats 4000000 in
example : Meets interface listingWrongTagCode listingSpec := by
  vc_meets

end RatsolTest.Listing
