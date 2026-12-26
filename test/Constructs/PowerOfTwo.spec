spec PowerOfTwo {
  function run(uint8 n) {
    reverts_if msg.value != 0;
    ensures total == 2 ** n; // wrong: ensures total == n * 2;
  }
}
