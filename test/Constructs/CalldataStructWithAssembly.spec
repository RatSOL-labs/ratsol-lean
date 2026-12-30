spec CalldataStructWithAssembly {
  function run(Pair p, Pair q, bool first) {
    reverts_if msg.value != 0;
    ensures total == (first ? p.x : q.x); // wrong: ensures total == p.x;
  }
}
