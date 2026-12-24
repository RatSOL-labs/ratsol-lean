// Specification of src/Tally.sol, checked by ratsol-lean against solc's Yul for the contract.
//
// Each function's clauses say when a call reverts (reverts_if: exactly then) and what holds after a
// call that does not (ensures). Unprefixed state variables in ensures are read after the call,
// old(...) before it. Arithmetic is on integers: it does not wrap around. Calls are well-encoded:
// arguments of the declared types, any caller, any msg.value and any storage in which the invariant
// holds. A call that does not revert must keep the invariant; that the deployment establishes it is
// a separate theorem in ratsol-lean. sum(m) adds up the values of the mapping m over every address.
spec Tally {
  // The counts add up to the total.
  invariant sum(counts) == total;

  // add(x) adds x, capped at cap, to the caller's count and to the total. It reverts if either sum
  // would overflow, and is not payable.
  function add(uint256 x) {
    reverts_if msg.value != 0;
    reverts_if counts[msg.sender] + (x < cap ? x : cap) > type(uint256).max;
    reverts_if total + (x < cap ? x : cap) > type(uint256).max;
    ensures counts[msg.sender] == old(counts[msg.sender] + (x < cap ? x : cap));
    ensures total == old(total + (x < cap ? x : cap));
    ensures cap == old(cap);
    ensures forall (address a) a != msg.sender ==> counts[a] == old(counts[a]);
  }

  // The getters of the public variables.
  function counts(address a) returns (uint256) {
    reverts_if msg.value != 0;
    ensures result == counts[a];
    ensures total == old(total) && cap == old(cap);
    ensures forall (address b) counts[b] == old(counts[b]);
  }

  function total() returns (uint256) {
    reverts_if msg.value != 0;
    ensures result == total;
    ensures total == old(total) && cap == old(cap);
    ensures forall (address b) counts[b] == old(counts[b]);
  }

  function cap() returns (uint256) {
    reverts_if msg.value != 0;
    ensures result == cap;
    ensures total == old(total) && cap == old(cap);
    ensures forall (address b) counts[b] == old(counts[b]);
  }
}
