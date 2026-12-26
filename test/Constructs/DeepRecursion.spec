spec DeepRecursion {
  function run(uint8 n) {
    reverts_if msg.value != 0;
    reverts_if n < 200; // wrong: reverts_if n <= 200;
    ensures total == n * 2;
  }
}
