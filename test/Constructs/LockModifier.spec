spec LockModifier {
  function run(uint256 x) {
    reverts_if msg.value != 0;
    reverts_if locked != 0;
    ensures total == x && locked == 0; // wrong: ensures total == x && locked == 1;
  }
}
