spec RequireCustomError {
  function run(uint256 x) {
    reverts_if msg.value != 0;
    reverts_if x == 0; // wrong: reverts_if x <= 1;
    ensures total == x;
  }
}
