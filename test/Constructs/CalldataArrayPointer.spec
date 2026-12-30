spec CalldataArrayPointer {
  function run(uint128 x) {
    reverts_if true; // wrong: reverts_if false;
  }
}
