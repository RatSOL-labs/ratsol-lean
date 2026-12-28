spec CustomErrorWithArgument {
  function run(uint256 x) {
    reverts_if msg.value != 0;
    reverts_if x > 100; // wrong: reverts_if x >= 100;
    ensures total == x;
  }
}
