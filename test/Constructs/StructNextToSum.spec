spec StructNextToSum {
  invariant sum(shares) == total; // wrong: invariant sum(shares) == total * 2;
  function run(uint256 y) {
    requires total < type(uint256).max;
    reverts_if msg.value != 0 || shares[msg.sender] != 0;
    ensures points[msg.sender].y == y;
  }
}
