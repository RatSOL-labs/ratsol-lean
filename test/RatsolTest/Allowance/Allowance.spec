// Specification of Allowance.sol.
spec Allowance {
  invariant sum(balances) == supply;

  function approve(address spender, uint256 value) returns (bool) {
    reverts_if msg.value != 0;
    ensures result;
    ensures allowance[msg.sender][spender] == value;
    ensures forall (address a) forall (address b)
      a != msg.sender || b != spender ==> allowance[a][b] == old(allowance[a][b]);
    ensures forall (address a) balances[a] == old(balances[a]);
    ensures owner == old(owner);
  }

  function increase(address spender, uint256 by) {
    reverts_if msg.value != 0;
    reverts_if allowance[msg.sender][spender] + by > type(uint256).max;
    ensures allowance[msg.sender][spender] == old(allowance[msg.sender][spender]) + by;
    ensures forall (address b) b != spender ==>
      allowance[msg.sender][b] == old(allowance[msg.sender][b]);
  }

  function revokeForOwner(address spender) {
    reverts_if msg.value != 0;
    reverts_if msg.sender != spender;
    ensures allowance[owner][spender] == 0;
    ensures owner == old(owner);
  }

  function transferFrom(address from, address to, uint256 value) returns (bool) {
    reverts_if msg.value != 0;
    reverts_if allowance[from][msg.sender] < value;
    reverts_if balances[from] < value;
    reverts_if from != to && balances[to] + value > type(uint256).max;
    ensures result;
    ensures allowance[from][msg.sender] == old(allowance[from][msg.sender]) - value;
    ensures from != to ==> balances[from] == old(balances[from]) - value;
    ensures from != to ==> balances[to] == old(balances[to]) + value;
    ensures from == to ==> balances[to] == old(balances[to]);
    ensures forall (address a) forall (address b)
      a != from || b != msg.sender ==> allowance[a][b] == old(allowance[a][b]);
    ensures forall (address a) a != from && a != to ==> balances[a] == old(balances[a]);
  }

  function allowance(address a, address b) returns (uint256) {
    reverts_if msg.value != 0;
    ensures result == allowance[a][b];
  }

  function balances(address a) returns (uint256) {
    reverts_if msg.value != 0;
    ensures result == balances[a];
  }

  function supply() returns (uint256) { reverts_if msg.value != 0; ensures result == supply; }
  function owner() returns (address) { reverts_if msg.value != 0; ensures result == owner; }
}
