spec PublicConstant {
  function run(uint256 x) {
    reverts_if msg.value != 0;
    reverts_if x > 100;
    ensures total == x;
  }

  function LIMIT() returns (uint256) {
    reverts_if msg.value != 0;
    ensures result == 100; // wrong: ensures result == 101;
  }

  function NAME() {
    reverts_if msg.value != 0;
  }
}
