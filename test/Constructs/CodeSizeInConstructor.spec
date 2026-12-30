spec CodeSizeInConstructor {
  invariant supply == 100; // wrong: invariant supply == 0;

  function run() {
    reverts_if msg.value != 0;
    ensures supply == 100;
  }
}
