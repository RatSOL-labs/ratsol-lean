import RatsolTest.Tally.Spec
import RatsolTest.Vault.Spec
import RatsolTest.Range.Spec
import Ratsol.VC.Meets
import Ratsol.Axioms

/-!
# `vc_meets` on specifications with invariants

Range's specification with an invariant (`Invariants/Range.spec`): Range keeps `low <= high`, which
`include` assumed as a `requires` before. The specifications of Token, Tally and Vault have their
invariants in ratsol-examples itself: the balances add up to the total supply, the counts to the
total, and Vault's balances are what was deposited and not withdrawn, with two ghost variables
(`Token/VC.lean`, `Tally/VC.lean`, `Vault/VC.lean`). `vc_meets` proves that every function keeps its
invariant, from the facts that `vc_sum_facts` adds about the sums after each write. That Range's
constructor establishes its invariant is a separate statement (`Checked.initStatement`), not proved
here.

Controls: an invariant that a function does not keep is reported open, on that function only, with
the half that asks for the invariant: Vault without the update of `withdrawn` in `withdraw`, and
Tally with counts that add up to twice the total.
-/

namespace RatsolTest.VC.Invariants

open Ratsol.Spec

set_option maxHeartbeats 4000000 in
/-- Every function of Range keeps `low <= high`. -/
theorem range_keeps_invariant :
    Meets RatsolTest.Range.interface RatsolTest.Range.rangeCode (include_str "Invariants/Range.spec") := by
  vc_meets

#assert_proved range_keeps_invariant

-- `withdraw` lowers the sum of the balances, and without an update of `withdrawn` nothing makes up
-- for it
/--
withdraw(uint256): when reverts_if does not hold, the call must end normally and ensures and the invariant must hold; 1 goal left open:
-/
#guard_msgs (substring := true) in
set_option maxHeartbeats 4000000 in
example : Meets RatsolTest.Vault.interface RatsolTest.Vault.vaultCode "spec Vault {
    ghost uint256 deposited = 0;
    ghost uint256 withdrawn = 0;
    invariant sum(balances) + withdrawn == deposited;
    function deposit() {
      reverts_if balances[msg.sender] + msg.value > type(uint256).max;
      update deposited = deposited + msg.value; }
    function withdraw(uint256 amount) {
      reverts_if msg.value != 0; reverts_if balances[msg.sender] < amount; }
    function balances(address a) returns (uint256) { reverts_if msg.value != 0; } }" := by
  vc_meets

-- `add` adds the same amount to a count and to the total, which does not keep the counts at twice
-- the total
/--
add(uint256): when reverts_if does not hold, the call must end normally and ensures and the invariant must hold; 2 goals left open:
-/
#guard_msgs (substring := true) in
set_option maxHeartbeats 4000000 in
example : Meets RatsolTest.Tally.interface RatsolTest.Tally.tallyCode "spec Tally {
    invariant sum(counts) == 2 * total;
    function add(uint256 x) {
      reverts_if msg.value != 0;
      reverts_if counts[msg.sender] + (x < cap ? x : cap) > type(uint256).max;
      reverts_if total + (x < cap ? x : cap) > type(uint256).max; }
    function counts(address a) returns (uint256) { reverts_if msg.value != 0; }
    function total() returns (uint256) { reverts_if msg.value != 0; }
    function cap() returns (uint256) { reverts_if msg.value != 0; } }" := by
  vc_meets

end RatsolTest.VC.Invariants
