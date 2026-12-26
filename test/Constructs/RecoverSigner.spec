spec RecoverSigner {
  function run(bytes32 h, uint8 v, bytes32 r, bytes32 s, uint256 x) {
    reverts_if msg.value != 0;
    ensures total == x; // wrong: ensures total == x + 1;
  }
}
