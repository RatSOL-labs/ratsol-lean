spec AssemblyReturn {
  function run(uint256 x) returns (uint256) {
    reverts_if msg.value != 0;
    ensures total == x && result == x; // wrong: ensures total == x && result == 0;
  }
}
