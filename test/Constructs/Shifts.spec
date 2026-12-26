spec Shifts {
  function run(uint256 x) {
    reverts_if msg.value != 0;
    ensures total == x / 256 % 256; // wrong: ensures total == x % 256;
  }
}
