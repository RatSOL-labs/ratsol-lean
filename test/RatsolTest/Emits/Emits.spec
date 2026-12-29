// Specification of Emits.sol: the events of each function, in order.
spec Emits {
  function pay(address to, uint128 amount) {
    reverts_if msg.value != 0;
    reverts_if amount < fee;
    ensures fee == old(fee);
    emits FeePaid(msg.sender, fee) if fee != 0;
    emits Paid(msg.sender, to, amount - fee);
  }

  function tag(bytes4 name, int64 delta, bytes20 note) {
    reverts_if msg.value != 0;
    emits Tagged(name, delta, delta < 0, note);
  }

  function reset() {
    reverts_if msg.value != 0;
    ensures fee == 0;
    emits Reset();
  }

  function raise(uint128 by) returns (uint256 raised) {
    reverts_if msg.value != 0;
    reverts_if fee + by > type(uint256).max;
    ensures raised == old(fee) + by && fee == raised;
    emits Raised(raised) if raised > 10;
  }

  // No event at all.
  function quiet() returns (bool) {
    reverts_if msg.value != 0;
    ensures result;
    emits Reset() if false;
  }

  function fee() returns (uint256) { reverts_if msg.value != 0; ensures result == fee; }
}
