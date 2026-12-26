spec NestedMapping {
  function run(address a, uint256 x) {
    reverts_if msg.value != 0;
    ensures total == x;
    ensures values[msg.sender][a] == x; // wrong: ensures values[a][msg.sender] == x;
  }
}
