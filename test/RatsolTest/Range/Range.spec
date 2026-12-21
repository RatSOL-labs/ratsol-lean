// Specification of src/Range.sol, checked by ratsol-lean against solc's Yul for the contract.
//
// Each function's clauses say when a call reverts (reverts_if: exactly then) and what holds after a
// call that does not (ensures). Unprefixed state variables in ensures are read after the call,
// old(...) before it. Calls are well-encoded: arguments of the declared types, any caller, any
// msg.value and any storage.
spec Range {
  // include(x) widens [low, high] to contain x: low becomes the smaller of x and low, high the
  // larger of x and high. It reverts when frozen, and is not payable.
  //
  // `requires low <= high`: the contract keeps this invariant (its assert checks it), and from a
  // storage that breaks it include can panic. Until invariants are part of specifications, it is
  // stated as an assumption here.
  function include(uint128 x) {
    requires low <= high;
    reverts_if msg.value != 0 || frozen;
    ensures low == (x < old(low) ? x : old(low));
    ensures high == (x > old(high) ? x : old(high));
    ensures keeper == old(keeper) && frozen == old(frozen);
  }

  // Only the keeper sets the flag, and setFrozen is not payable.
  function setFrozen(bool f) {
    reverts_if msg.value != 0 || msg.sender != keeper;
    ensures frozen == f;
    ensures low == old(low) && high == old(high) && keeper == old(keeper);
  }

  // The getters of the public variables.
  function low() returns (uint128) {
    reverts_if msg.value != 0;
    ensures result == low;
    ensures low == old(low) && high == old(high) && keeper == old(keeper) && frozen == old(frozen);
  }

  function high() returns (uint128) {
    reverts_if msg.value != 0;
    ensures result == high;
    ensures low == old(low) && high == old(high) && keeper == old(keeper) && frozen == old(frozen);
  }

  function keeper() returns (address) {
    reverts_if msg.value != 0;
    ensures result == keeper;
    ensures low == old(low) && high == old(high) && keeper == old(keeper) && frozen == old(frozen);
  }

  function frozen() returns (bool) {
    reverts_if msg.value != 0;
    ensures result == frozen;
    ensures low == old(low) && high == old(high) && keeper == old(keeper) && frozen == old(frozen);
  }
}
