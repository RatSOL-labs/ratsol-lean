spec OwnAddress {
  function run(uint256 x) {
    reverts_if msg.value != 0;
    reverts_if msg.sender == address(this);
    ensures total == x; // wrong: ensures total == x + 1;
  }
}
