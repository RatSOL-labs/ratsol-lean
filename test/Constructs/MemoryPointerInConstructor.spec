spec MemoryPointerInConstructor {
  invariant fee < 256; // wrong: invariant fee < 100;

  function run(uint8 x) {
    reverts_if msg.value != 0;
    ensures fee == x;
  }
}
