spec AssemblyReturnDataCopy {
  function run(uint256 x) {
    reverts_if true; // wrong: reverts_if msg.value != 0;
    ensures total == x;
  }
}
