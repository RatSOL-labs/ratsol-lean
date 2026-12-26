spec StructMemory {
  function run(uint256 a, uint256 b) {
    reverts_if msg.value != 0;
    ensures total == b; // wrong: ensures total == a;
  }
}
