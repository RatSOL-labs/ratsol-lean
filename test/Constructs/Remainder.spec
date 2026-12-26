spec Remainder {
  function run(uint256 a, uint256 b) {
    reverts_if msg.value != 0;
    reverts_if b == 0;
    ensures total == a % b; // wrong: ensures total == a;
  }
}
