spec CalldataPointerInFreeFunction {
  function run(uint256 x) {
    reverts_if true; // wrong: reverts_if false;
  }
}
