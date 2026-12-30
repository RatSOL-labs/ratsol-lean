spec ReturnInFunctionOnly {
  function run(uint8 x) returns (uint256) {
    reverts_if msg.value != 0;
    ensures result == x;
    ensures fee == x; // wrong: ensures fee == x + 1;
  }
}
