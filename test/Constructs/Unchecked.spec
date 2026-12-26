spec Unchecked {
  function run(uint256 x) {
    reverts_if msg.value != 0;
    ensures total == (old(total) + x) % 2 ** 256; // wrong: ensures total == old(total) + x;
  }
}
