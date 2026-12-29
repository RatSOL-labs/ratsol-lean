spec ReturnedStruct {
  function run(address owner) returns (Box) {
    reverts_if msg.value != 0;
    ensures result.owner == boxes[owner].owner && result.opened == boxes[owner].opened;
    ensures result.high.y == boxes[owner].high.y; // wrong: ensures result.high.y == boxes[owner].high.x;
  }
}
