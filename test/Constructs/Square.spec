spec Square {
  function run(uint8 a) {
    reverts_if msg.value != 0;
    ensures total == a * a; // wrong: ensures total == a * 2;
  }
}
