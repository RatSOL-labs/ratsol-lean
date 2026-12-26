spec EnumLocal {
  function run(uint256 x) {
    reverts_if msg.value != 0;
    reverts_if x > 1; // wrong: reverts_if x > 2;
    ensures total == x;
  }
}
