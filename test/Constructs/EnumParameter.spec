spec EnumParameter {
  function run(uint8 x) {
    reverts_if msg.value != 0;
    ensures total == x; // wrong: ensures total == x + 1;
  }
}
