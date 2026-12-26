spec MulMod {
  function run(uint256 a, uint256 b) {
    reverts_if msg.value != 0;
    ensures total == a * b % 7; // wrong: ensures total == a * b % 5;
  }
}
