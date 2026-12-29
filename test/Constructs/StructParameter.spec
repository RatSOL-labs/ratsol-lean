spec StructParameter {
  function run(Point p) {
    reverts_if msg.value != 0;
    ensures total == p.x; // wrong: ensures total == p.y;
  }
}
