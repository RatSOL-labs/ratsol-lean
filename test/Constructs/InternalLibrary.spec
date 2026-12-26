spec InternalLibrary {
  function run(uint256 a, uint256 b) {
    reverts_if msg.value != 0;
    ensures total == (a > b ? a : b); // wrong: ensures total == a;
  }
}
