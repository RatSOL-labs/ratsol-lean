spec OnlyOwnerModifier {
  function run(uint256 x) {
    reverts_if msg.value != 0;
    reverts_if msg.sender != owner; // wrong: reverts_if false;
    ensures total == x;
  }
}
