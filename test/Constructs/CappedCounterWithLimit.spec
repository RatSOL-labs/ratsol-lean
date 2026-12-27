spec CappedCounterWithLimit {
  invariant count <= limit; // wrong: invariant limit > 0;

  function run() {
    reverts_if msg.value != 0;
    reverts_if count >= limit;
    ensures count == old(count) + 1;
    ensures limit == old(limit);
  }
}
