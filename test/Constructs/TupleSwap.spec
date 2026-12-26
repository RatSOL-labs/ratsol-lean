spec TupleSwap {
  function run() {
    reverts_if msg.value != 0;
    ensures total == old(other) && other == old(total); // wrong: ensures total == old(other) && other == old(other);
  }
}
