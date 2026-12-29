// Specification of src/ERC20.sol, checked by ratsol-lean against solc's Yul for the contract.
//
// Each function's clauses say when a call reverts (reverts_if: exactly then) and what holds after a
// call that does not (ensures). Unprefixed state variables in ensures are read after the call,
// old(...) before it. Arithmetic is on integers: it does not wrap around. Calls are well-encoded:
// arguments of the declared types, any caller, any msg.value and any storage. emits lists the events of
// a call that does not revert: exactly these, in this order.
spec ERC20 {
  // approve sets the allowance of `spender` over the caller's tokens to value, whatever it was, and
  // returns true. No other allowance, no balance, and not the total supply, changes.
  function approve(address spender, uint256 value) returns (bool) {
    reverts_if msg.value != 0;
    ensures allowance[msg.sender][spender] == value;
    ensures forall (address a) forall (address b)
      a != msg.sender || b != spender ==> allowance[a][b] == old(allowance[a][b]);
    ensures forall (address a) balanceOf[a] == old(balanceOf[a]);
    ensures totalSupply == old(totalSupply);
    ensures result;
    emits Approval(msg.sender, spender, value);
  }

  // transfer moves value from the caller to `to` and returns true. It needs enough balance and
  // reverts if the receiver's balance would overflow. A transfer to oneself changes no balance. No
  // other balance, no allowance, and not the total supply, changes.
  function transfer(address to, uint256 value) returns (bool) {
    reverts_if msg.value != 0;
    reverts_if balanceOf[msg.sender] < value;
    reverts_if to != msg.sender && balanceOf[to] + value > type(uint256).max;
    ensures to != msg.sender ==>
      balanceOf[msg.sender] == old(balanceOf[msg.sender]) - value &&
      balanceOf[to] == old(balanceOf[to]) + value;
    ensures to == msg.sender ==> balanceOf[msg.sender] == old(balanceOf[msg.sender]);
    ensures forall (address a) a != msg.sender && a != to ==> balanceOf[a] == old(balanceOf[a]);
    ensures forall (address a) forall (address b) allowance[a][b] == old(allowance[a][b]);
    ensures totalSupply == old(totalSupply);
    ensures result;
    emits Transfer(msg.sender, to, value);
  }

  // transferFrom moves value from `from` to `to`, as transfer does, and returns true. It needs an
  // allowance of the caller over the tokens of `from` of at least value, and lowers it by value,
  // unless it is type(uint256).max, which stays as it is. No other allowance changes.
  function transferFrom(address from, address to, uint256 value) returns (bool) {
    reverts_if msg.value != 0;
    reverts_if allowance[from][msg.sender] < value;
    reverts_if balanceOf[from] < value;
    reverts_if to != from && balanceOf[to] + value > type(uint256).max;
    ensures old(allowance[from][msg.sender]) != type(uint256).max ==>
      allowance[from][msg.sender] == old(allowance[from][msg.sender]) - value;
    ensures old(allowance[from][msg.sender]) == type(uint256).max ==>
      allowance[from][msg.sender] == type(uint256).max;
    ensures forall (address a) forall (address b)
      a != from || b != msg.sender ==> allowance[a][b] == old(allowance[a][b]);
    ensures to != from ==>
      balanceOf[from] == old(balanceOf[from]) - value &&
      balanceOf[to] == old(balanceOf[to]) + value;
    ensures to == from ==> balanceOf[from] == old(balanceOf[from]);
    ensures forall (address a) a != from && a != to ==> balanceOf[a] == old(balanceOf[a]);
    ensures totalSupply == old(totalSupply);
    ensures result;
    emits Transfer(from, to, value);
  }

  // The getters of the public variables.
  function balanceOf(address a) returns (uint256) {
    reverts_if msg.value != 0;
    ensures result == balanceOf[a];
    ensures totalSupply == old(totalSupply);
    ensures forall (address b) balanceOf[b] == old(balanceOf[b]);
    ensures forall (address b) forall (address c) allowance[b][c] == old(allowance[b][c]);
  }

  function allowance(address a, address b) returns (uint256) {
    reverts_if msg.value != 0;
    ensures result == allowance[a][b];
    ensures totalSupply == old(totalSupply);
    ensures forall (address c) balanceOf[c] == old(balanceOf[c]);
    ensures forall (address c) forall (address d) allowance[c][d] == old(allowance[c][d]);
  }

  function totalSupply() returns (uint256) {
    reverts_if msg.value != 0;
    ensures result == totalSupply;
    ensures totalSupply == old(totalSupply);
    ensures forall (address b) balanceOf[b] == old(balanceOf[b]);
    ensures forall (address b) forall (address c) allowance[b][c] == old(allowance[b][c]);
  }
}
