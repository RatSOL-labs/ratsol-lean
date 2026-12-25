// What src/Listing.sol must do, in Ratsol's specification language.
//
// Every value type but bool has a field here: price is a uint96 above the seller's address in slot 0;
// expiry (uint64), extensions (uint8) and tag (bytes4) share slot 1; terms (bytes32) fills slot 2.
// Each function says what happens to every field, so a write that spills into a neighbour is caught.
spec Listing {
  // Only the seller changes the listing, no function is payable, and a price that does not fit in a
  // uint96 reverts.
  function raise(uint96 by) {
    reverts_if msg.value != 0 || msg.sender != seller;
    reverts_if price + by > type(uint96).max;
    ensures price == old(price) + by;
    ensures seller == old(seller) && expiry == old(expiry) && extensions == old(extensions);
    ensures tag == old(tag) && terms == old(terms);
  }

  // The new expiry must be later, and a listing can be extended 255 times.
  function extend(uint64 until) {
    reverts_if msg.value != 0 || msg.sender != seller;
    reverts_if until <= expiry || extensions == type(uint8).max;
    ensures expiry == until && extensions == old(extensions) + 1;
    ensures seller == old(seller) && price == old(price) && tag == old(tag) && terms == old(terms);
  }

  function describe(bytes4 newTag, bytes32 newTerms) {
    reverts_if msg.value != 0 || msg.sender != seller;
    ensures tag == newTag && terms == newTerms;
    ensures seller == old(seller) && price == old(price);
    ensures expiry == old(expiry) && extensions == old(extensions);
  }

  function isTagged(bytes4 t) returns (bool) {
    reverts_if msg.value != 0;
    ensures result == (tag == t);
    ensures seller == old(seller) && price == old(price) && expiry == old(expiry);
    ensures extensions == old(extensions) && tag == old(tag) && terms == old(terms);
  }

  // The getters of the public variables.
  function seller() returns (address) {
    reverts_if msg.value != 0;
    ensures result == seller;
    ensures seller == old(seller) && price == old(price) && expiry == old(expiry);
    ensures extensions == old(extensions) && tag == old(tag) && terms == old(terms);
  }

  function price() returns (uint96) {
    reverts_if msg.value != 0;
    ensures result == price;
    ensures seller == old(seller) && price == old(price) && expiry == old(expiry);
    ensures extensions == old(extensions) && tag == old(tag) && terms == old(terms);
  }

  function expiry() returns (uint64) {
    reverts_if msg.value != 0;
    ensures result == expiry;
    ensures seller == old(seller) && price == old(price) && expiry == old(expiry);
    ensures extensions == old(extensions) && tag == old(tag) && terms == old(terms);
  }

  function extensions() returns (uint8) {
    reverts_if msg.value != 0;
    ensures result == extensions;
    ensures seller == old(seller) && price == old(price) && expiry == old(expiry);
    ensures extensions == old(extensions) && tag == old(tag) && terms == old(terms);
  }

  function tag() returns (bytes4) {
    reverts_if msg.value != 0;
    ensures result == tag;
    ensures seller == old(seller) && price == old(price) && expiry == old(expiry);
    ensures extensions == old(extensions) && tag == old(tag) && terms == old(terms);
  }

  function terms() returns (bytes32) {
    reverts_if msg.value != 0;
    ensures result == terms;
    ensures seller == old(seller) && price == old(price) && expiry == old(expiry);
    ensures extensions == old(extensions) && tag == old(tag) && terms == old(terms);
  }
}
