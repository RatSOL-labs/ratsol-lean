spec WhileLoop {
  function run(uint8 n) {
    reverts_if msg.value != 0;
    ensures total == n; // wrong: ensures total == n + 1;
  }
}
