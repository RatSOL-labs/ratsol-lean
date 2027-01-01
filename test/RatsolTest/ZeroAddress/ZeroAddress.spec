// Specification of ZeroAddress.sol: address(0) in an invariant, in reverts_if, ensures and emits,
// and as a key of both mappings.
spec ZeroAddress {
  invariant balanceOf[address(0)] == 0;

  function mint(address to, uint256 amount) {
    reverts_if msg.value != 0;
    reverts_if to == address(0);
    reverts_if balanceOf[to] + amount > type(uint256).max;
    ensures balanceOf[to] == old(balanceOf[to]) + amount;
    emits Transfer(address(0), to, amount);
  }

  function burn(uint256 amount) {
    reverts_if msg.value != 0;
    reverts_if balanceOf[msg.sender] < amount;
    ensures balanceOf[msg.sender] == old(balanceOf[msg.sender]) - amount;
    emits Transfer(msg.sender, address(0), amount);
  }

  function approve(address spender, uint256 amount) {
    reverts_if msg.value != 0;
    reverts_if spender == address(0);
    ensures allowance[msg.sender][spender] == amount;
    ensures allowance[msg.sender][address(0)] == old(allowance[msg.sender][address(0)]);
    ensures msg.sender != address(0) ==>
      allowance[address(0)][spender] == old(allowance[address(0)][spender]);
  }

  function renounce() {
    reverts_if msg.value != 0;
    reverts_if msg.sender != owner;
    ensures owner == address(0);
  }

  function zeroBalance() returns (uint256) {
    reverts_if msg.value != 0;
    ensures result == balanceOf[address(0)];
  }

  function balanceOf(address a) returns (uint256) {
    reverts_if msg.value != 0;
    ensures result == balanceOf[a];
  }

  function allowance(address a, address b) returns (uint256) {
    reverts_if msg.value != 0;
    ensures result == allowance[a][b];
  }

  function owner() returns (address) { reverts_if msg.value != 0; ensures result == owner; }
}
