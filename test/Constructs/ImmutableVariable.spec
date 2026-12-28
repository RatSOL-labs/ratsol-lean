spec ImmutableVariable {
  function run(uint256 x) {
    reverts_if msg.value != 0;
    reverts_if x > limit; // wrong: reverts_if x >= limit;
    ensures total == x;
  }
}
