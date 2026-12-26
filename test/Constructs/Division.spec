spec Division {
  function run(uint256 a, uint256 b) {
    reverts_if msg.value != 0;
    reverts_if b == 0; // wrong: reverts_if b == 1;
    ensures total == a / b;
  }
}
