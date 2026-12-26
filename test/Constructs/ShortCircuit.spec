spec ShortCircuit {
  function run(uint256 x) {
    reverts_if msg.value != 0;
    reverts_if msg.sender != owner && (x <= 10 || x >= 20); // wrong: reverts_if msg.sender != owner && (x < 10 || x >= 20);
    ensures total == x;
  }
}
