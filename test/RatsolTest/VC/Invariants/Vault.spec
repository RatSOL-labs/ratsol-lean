// Vault.spec of ratsol-examples with two ghost variables, what was deposited and what was
// withdrawn, and an invariant: the balances are what was deposited and not withdrawn.
//
// Each function's clauses say when a call reverts (reverts_if: exactly then) and what holds after a
// call that does not (ensures). Unprefixed state variables in ensures are read after the call,
// old(...) before it. Arithmetic is on integers: it does not wrap around. Calls are well-encoded:
// arguments of the declared types, any caller, any msg.value and any storage.
spec Vault {
  ghost uint256 deposited = 0;
  ghost uint256 withdrawn = 0;
  invariant sum(balances) + withdrawn == deposited;

  // A deposit credits msg.value to the caller; it reverts only if the balance would overflow.
  function deposit() {
    reverts_if balances[msg.sender] + msg.value > type(uint256).max;
    ensures balances[msg.sender] == old(balances[msg.sender]) + msg.value;
    ensures forall (address a) a != msg.sender ==> balances[a] == old(balances[a]);
    update deposited = deposited + msg.value;
  }

  // A withdrawal debits the caller's balance and nobody else's; it needs enough balance and is
  // not payable.
  function withdraw(uint256 amount) {
    reverts_if msg.value != 0;
    reverts_if balances[msg.sender] < amount;
    ensures balances[msg.sender] == old(balances[msg.sender]) - amount;
    ensures forall (address a) a != msg.sender ==> balances[a] == old(balances[a]);
    update withdrawn = withdrawn + amount;
  }

  // The getter of the public mapping.
  function balances(address a) returns (uint256) {
    reverts_if msg.value != 0;
    ensures result == balances[a];
    ensures forall (address b) balances[b] == old(balances[b]);
  }
}
