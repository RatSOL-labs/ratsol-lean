spec IndexedArrayMemory {
  function run(uint256 a, uint256 b, uint256 i) {
    reverts_if msg.value != 0;
    reverts_if i >= 2; // wrong: reverts_if i > 2;
    ensures total == (i == 0 ? a : b);
  }
}
