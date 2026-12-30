spec ReturnDataCopyInConstructor {
  function run(uint8 x) {
    reverts_if msg.value != 0;
    ensures fee == x; // wrong: ensures fee == x + 1;
  }
}
