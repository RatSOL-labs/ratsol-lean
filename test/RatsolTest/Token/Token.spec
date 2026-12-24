// Specification of src/Token.sol, checked by ratsol-lean against solc's Yul for the contract.
//
// Each function's clauses say when a call reverts (reverts_if: exactly then) and what holds after a
// call that does not (ensures). Unprefixed state variables in ensures are read after the call,
// old(...) before it. Arithmetic is on integers: it does not wrap around. Calls are well-encoded:
// arguments of the declared types, any caller, any msg.value and any storage in which the invariant
// holds. A call that does not revert must keep the invariant; that the deployment establishes it is
// a separate theorem in ratsol-lean. sum(m) adds up the values of the mapping m over every address.
spec Token {
  // The balances add up to the total supply.
  invariant sum(balanceOf) == totalSupply;

  // transfer moves amount from the caller to `to` and returns true. It needs enough balance, reverts
  // if the receiver's balance would overflow, and is not payable. A transfer to oneself changes
  // nothing. No other balance, and not the total supply, changes.
  function transfer(address to, uint256 amount) returns (bool) {
    reverts_if msg.value != 0;
    reverts_if balanceOf[msg.sender] < amount;
    reverts_if to != msg.sender && balanceOf[to] + amount > type(uint256).max;
    ensures to != msg.sender ==>
      balanceOf[msg.sender] == old(balanceOf[msg.sender]) - amount &&
      balanceOf[to] == old(balanceOf[to]) + amount;
    ensures to == msg.sender ==> balanceOf[msg.sender] == old(balanceOf[msg.sender]);
    ensures forall (address a) a != msg.sender && a != to ==> balanceOf[a] == old(balanceOf[a]);
    ensures totalSupply == old(totalSupply);
    ensures result;
  }

  // The getters of the public variables.
  function balanceOf(address a) returns (uint256) {
    reverts_if msg.value != 0;
    ensures result == balanceOf[a];
    ensures totalSupply == old(totalSupply);
    ensures forall (address b) balanceOf[b] == old(balanceOf[b]);
  }

  function totalSupply() returns (uint256) {
    reverts_if msg.value != 0;
    ensures result == totalSupply;
    ensures totalSupply == old(totalSupply);
    ensures forall (address b) balanceOf[b] == old(balanceOf[b]);
  }
}
