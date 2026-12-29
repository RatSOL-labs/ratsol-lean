spec StructInMapping {
  function run(uint256 x) {
    reverts_if msg.value != 0;
    ensures points[msg.sender].y == old(points[msg.sender].y);
    ensures points[msg.sender].x == x; // wrong: ensures points[msg.sender].y == x;
    ensures total == x;
  }
}
