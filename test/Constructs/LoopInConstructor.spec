spec LoopInConstructor {
  invariant total <= 300; // wrong: invariant total < 256;

  function run(uint8 x) {
    reverts_if msg.value != 0;
    ensures total == x;
  }
}
