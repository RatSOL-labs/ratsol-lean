spec CustomError {
  function run(uint256 x) {
    reverts_if msg.value != 0;
    reverts_if x < 10; // wrong: reverts_if x <= 10;
    ensures total == x;
  }
}
