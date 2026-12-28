spec Receive {
  function run(uint256 x) {
    reverts_if msg.value != 0;
    ensures total == x;
  }
  receive() {
    ensures total == 0; // wrong: ensures total == old(total);
  }
}
