// Specification of src/Position.sol, checked by ratsol-lean against solc's Yul for the contract.
//
// Each function's clauses say when a call reverts (reverts_if: exactly then) and what holds after a
// call that does not (ensures). Unprefixed state variables in ensures are read after the call,
// old(...) before it. Calls are well-encoded: arguments of the declared types, any caller, any
// msg.value and any storage. Numbers are integers, negative ones included: pnl + delta is the exact
// sum, and a call whose sum is not an int256 reverts.
spec Position {
  // Only the keeper settles a profit or, for a negative delta, a loss.
  function settle(int256 delta) {
    reverts_if msg.value != 0 || msg.sender != keeper;
    reverts_if pnl + delta < type(int256).min || pnl + delta > type(int256).max;
    ensures pnl == old(pnl) + delta;
    ensures tick == old(tick) && lower == old(lower) && keeper == old(keeper);
  }

  // Only the keeper charges a fee; a negative one is a rebate.
  function charge(int256 fee) {
    reverts_if msg.value != 0 || msg.sender != keeper;
    reverts_if pnl - fee < type(int256).min || pnl - fee > type(int256).max;
    ensures pnl == old(pnl) - fee;
    ensures tick == old(tick) && lower == old(lower) && keeper == old(keeper);
  }

  // Anyone moves the tick, but not below its lower limit.
  function moveTick(int24 to) {
    reverts_if msg.value != 0 || to < lower;
    ensures tick == to;
    ensures pnl == old(pnl) && lower == old(lower) && keeper == old(keeper);
  }

  // Anyone shifts the tick, in either direction, as long as it stays an int24.
  function shift(int24 by) {
    reverts_if msg.value != 0;
    reverts_if tick + by < type(int24).min || tick + by > type(int24).max;
    ensures tick == old(tick) + by;
    ensures pnl == old(pnl) && lower == old(lower) && keeper == old(keeper);
  }

  // The getters of the public variables.
  function pnl() returns (int256) {
    reverts_if msg.value != 0;
    ensures result == pnl;
    ensures pnl == old(pnl) && tick == old(tick) && lower == old(lower) && keeper == old(keeper);
  }

  function tick() returns (int24) {
    reverts_if msg.value != 0;
    ensures result == tick;
    ensures pnl == old(pnl) && tick == old(tick) && lower == old(lower) && keeper == old(keeper);
  }

  function lower() returns (int24) {
    reverts_if msg.value != 0;
    ensures result == lower;
    ensures pnl == old(pnl) && tick == old(tick) && lower == old(lower) && keeper == old(keeper);
  }

  function keeper() returns (address) {
    reverts_if msg.value != 0;
    ensures result == keeper;
    ensures pnl == old(pnl) && tick == old(tick) && lower == old(lower) && keeper == old(keeper);
  }
}
