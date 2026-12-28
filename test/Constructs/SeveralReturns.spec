spec SeveralReturns {
  function run(uint256 x) returns (uint256 first, uint256 second) {
    reverts_if msg.value != 0;
    ensures total == x;
    ensures first == x && second == 1; // wrong: ensures first == 1 && second == x;
  }
}
