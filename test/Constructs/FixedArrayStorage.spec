spec FixedArrayStorage {
  function run(uint256 i, uint256 x) {
    reverts_if msg.value != 0;
    reverts_if i >= 3;
    ensures total == x; // wrong: ensures total == x + 1;
  }
}
