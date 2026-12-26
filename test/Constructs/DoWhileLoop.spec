spec DoWhileLoop {
  function run(uint8 n) {
    reverts_if msg.value != 0;
    ensures total == (n == 0 ? 1 : n); // wrong: ensures total == n;
  }
}
