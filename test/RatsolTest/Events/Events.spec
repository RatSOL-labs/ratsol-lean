// Specification of Events.sol: what each function does, and the events it emits.
spec Events {
  invariant sum(balances) == supply;

  function ping(uint256 value) {
    reverts_if msg.value != 0;
    ensures supply == old(supply) && owner == old(owner) && paused == old(paused);
    ensures forall (address a) balances[a] == old(balances[a]);
    emits Ping(value);
  }

  function pause(bool to) {
    reverts_if msg.value != 0;
    reverts_if msg.sender != owner;
    ensures paused == to && owner == old(owner) && supply == old(supply);
    ensures forall (address a) balances[a] == old(balances[a]);
    emits Paused(to);
  }

  function transferOwnership(address to) returns (uint256) {
    reverts_if msg.value != 0;
    reverts_if msg.sender != owner;
    ensures result == balances[to];
    ensures owner == to && paused == old(paused) && supply == old(supply);
    ensures forall (address a) balances[a] == old(balances[a]);
    emits OwnershipTransferred(old(owner), to);
  }

  function transfer(address to, uint256 value) returns (bool) {
    reverts_if msg.value != 0;
    reverts_if paused;
    reverts_if balances[msg.sender] < value;
    reverts_if to != msg.sender && balances[to] + value > type(uint256).max;
    ensures result;
    ensures msg.sender != to ==> balances[msg.sender] == old(balances[msg.sender]) - value;
    ensures msg.sender != to ==> balances[to] == old(balances[to]) + value;
    ensures msg.sender == to ==> balances[to] == old(balances[to]);
    ensures forall (address a) a != msg.sender && a != to ==> balances[a] == old(balances[a]);
    ensures supply == old(supply) && owner == old(owner) && paused == old(paused);
    emits Approval(msg.sender, value);
    emits Transfer(msg.sender, to, value);
    emits Moved(msg.sender, to, value, balances[msg.sender], balances[to]);
  }

  function balances(address a) returns (uint256) {
    reverts_if msg.value != 0;
    ensures result == balances[a];
  }

  function supply() returns (uint256) { reverts_if msg.value != 0; ensures result == supply; }
  function owner() returns (address) { reverts_if msg.value != 0; ensures result == owner; }
  function paused() returns (bool) {
    reverts_if msg.value != 0;
    ensures result ==> paused;
    ensures paused ==> result;
  }
}
