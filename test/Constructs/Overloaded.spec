spec Overloaded {
  function run(uint256 x) {
    reverts_if msg.value != 0;
    ensures total == x;
  }

  function run(uint256 x, uint256 y) {
    reverts_if msg.value != 0;
    ensures total == (x > y ? x : y); // wrong: ensures total == x;
  }
}
