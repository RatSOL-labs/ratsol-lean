spec EarlyReturn {
  function run(uint256 x) {
    reverts_if msg.value != 0;
    ensures total == (x == 0 ? old(total) : x); // wrong: ensures total == x;
  }
}
