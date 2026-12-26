spec AssemblyArithmetic {
  function run(uint8 x) {
    reverts_if msg.value != 0;
    ensures total == x * 2 + 1; // wrong: ensures total == x * 2;
  }
}
