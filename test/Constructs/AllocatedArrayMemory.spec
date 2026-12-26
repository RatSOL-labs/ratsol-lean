spec AllocatedArrayMemory {
  function run(uint256 a) {
    reverts_if msg.value != 0;
    ensures total == a; // wrong: ensures total == 0;
  }
}
