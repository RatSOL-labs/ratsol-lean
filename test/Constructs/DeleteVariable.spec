spec DeleteVariable {
  function run() {
    reverts_if msg.value != 0;
    ensures total == 0; // wrong: ensures total == old(total);
  }
}
