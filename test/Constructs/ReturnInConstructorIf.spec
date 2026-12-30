spec ReturnInConstructorIf {
  invariant owner == owner;

  function run(address newOwner) {
    reverts_if msg.value != 0 || msg.sender != owner;
    ensures owner == newOwner; // wrong: ensures owner == msg.sender;
  }
}
