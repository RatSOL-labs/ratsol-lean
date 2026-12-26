spec StructParameter {
  function run(uint256 x, uint256 y) {
    reverts_if msg.value != 0;
    ensures total == x; // wrong: ensures total == x + 1;
  }
}
