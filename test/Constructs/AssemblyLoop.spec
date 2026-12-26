spec AssemblyLoop {
  function run(uint8 n) {
    reverts_if msg.value != 0;
    ensures total == n * 2; // wrong: ensures total == n * 2 + 1;
  }
}
