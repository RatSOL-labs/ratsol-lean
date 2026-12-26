spec NamedReturn {
  function run(uint8 x) returns (uint256) {
    reverts_if msg.value != 0;
    ensures total == x;
    ensures result == x + 1; // wrong: ensures result == x;
  }
}
