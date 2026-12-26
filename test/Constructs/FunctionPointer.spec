spec FunctionPointer {
  function run(uint8 x, bool twice) {
    reverts_if msg.value != 0;
    ensures twice ==> total == x * 2; // wrong: ensures twice ==> total == x;
    ensures !twice ==> total == x;
  }
}
