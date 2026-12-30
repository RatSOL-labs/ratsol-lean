spec FunctionPointerToOtherStruct {
  function run(Narrow n) {
    reverts_if true; // wrong: reverts_if false;
  }
}
