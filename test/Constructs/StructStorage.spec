spec StructStorage {
  function run(uint256 x) {
    reverts_if msg.value != 0;
    ensures point.x == x && point.y == 1;
    ensures total == x; // wrong: ensures total == x + 1;
  }
}
