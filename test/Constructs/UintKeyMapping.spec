spec UintKeyMapping {
  function run(uint256 k, uint256 x) {
    reverts_if msg.value != 0;
    ensures total == x; // wrong: ensures total == x + 1;
  }
}
