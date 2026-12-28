import RatsolTest.Log2.Code
import Ratsol.VC.Meets

/-!
# `log2` by symbolic execution

`vc_meets` proves contracts that use `log2` with nothing written for each: the words that it computes
are rewritten to the logarithm (`Ratsol.VC.Log2`), whether `solc` writes the body into the caller or
keeps it as a function. The specification says which powers of two the argument lies between. The
logarithm of 0 is 0, as in OpenZeppelin, which a specification has to say on its own.

- `Log2Floor`, rounded down, and `Log2Ceil`, rounded up;
- `Log2Level`: the logarithm of a checked sum, written to the storage.

Controls: a logarithm rounded the other way, a bound that is off by one, or one that is false for 0,
is not proved.
-/

namespace RatsolTest.Log2

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Abi Ratsol.Layout Ratsol.Spec

def logInterface (contract : String) : Interface where
  contract := contract
  vars := []
  selectors := [("log(uint256)", 0xf82c50f1)]
  unselected := []

def floorSpec : String := "spec Log2Floor {
  function log(uint256 a) returns (uint256) {
    reverts_if msg.value != 0;
    ensures a == 0 ==> result == 0;
    ensures a > 0 ==> 2 ** result <= a;
    ensures a < 2 ** (result + 1);
  }
}"

set_option maxHeartbeats 4000000 in
theorem floor_meets : Meets (logInterface "Log2Floor") floorCode floorSpec := by vc_meets

#assert_proved floor_meets

def ceilSpec : String := "spec Log2Ceil {
  function log(uint256 a) returns (uint256) {
    reverts_if msg.value != 0;
    ensures a <= 2 ** result;
    ensures result == 0 || 2 ** (result - 1) < a;
  }
}"

set_option maxHeartbeats 4000000 in
theorem ceil_meets : Meets (logInterface "Log2Ceil") ceilCode ceilSpec := by vc_meets

#assert_proved ceil_meets

def levelInterface : Interface where
  contract := "Log2Level"
  vars := [⟨"size", .uint 256⟩, ⟨"level", .uint 256⟩]
  selectors := [("deposit(uint256)", 0xb6b55f25), ("levelOf(uint256)", 0x6d5e3032),
    ("size()", 0x949d225d), ("level()", 0x6fd5ae15)]
  unselected := []

def levelSpec : String := "spec Log2Level {
  function deposit(uint256 amount) returns (uint256) {
    reverts_if msg.value != 0;
    reverts_if size + amount > type(uint256).max;
    ensures size == old(size) + amount;
    ensures level == result;
    ensures size > 0 ==> 2 ** level <= size;
    ensures size < 2 ** (level + 1);
  }
  function levelOf(uint256 amount) returns (uint256) {
    reverts_if msg.value != 0;
    ensures amount > 0 ==> 2 ** result <= amount;
    ensures amount < 2 ** (result + 1);
    ensures size == old(size) && level == old(level);
  }
  function size() returns (uint256) { reverts_if msg.value != 0; ensures result == size; }
  function level() returns (uint256) { reverts_if msg.value != 0; ensures result == level; }
}"

set_option maxHeartbeats 4000000 in
theorem level_meets : Meets levelInterface levelCode levelSpec := by vc_meets

#assert_proved level_meets

/-! ## The words

The rewrites are of words, whatever code computes them, so they also apply to the body on any argument
below `2 ^ 256`. -/

/-- `or(r, shl(k, gt(shr(r, x), 2 ^ 2 ^ k - 1)))`. -/
def step (x r : UInt256) (k : Nat) : UInt256 :=
  r.lor (((x.shiftRight r).gt (.ofNat (2 ^ 2 ^ k - 1))).shiftLeft (.ofNat k))

/-- The word `log2` computes. -/
def word (x : UInt256) : UInt256 :=
  let r := (x.gt (.ofNat (2 ^ 128 - 1))).shiftLeft (.ofNat 7)
  let r := step x (step x (step x (step x (step x r 6) 5) 4) 3) 2
  r.lor ((x.shiftRight r).byteAt
    ((UInt256.ofNat 0x0101020202020303030303030303).shiftLeft (.ofNat 128)))

theorem word_eq (a : Nat) (ha : a < 2 ^ 256) : word (.ofNat a) = .ofNat a.log2 := by
  unfold word step
  vc_simp []
  rw [Nat.mod_eq_of_lt (a := a) (by omega)]

#assert_proved word_eq

/-! ## Controls -/

/-- `ceilSpec`'s bound for the contract that rounds down. -/
def floorAsCeil : String := "spec Log2Floor {
  function log(uint256 a) returns (uint256) {
    reverts_if msg.value != 0;
    ensures a <= 2 ** result;
  }
}"

/-- Forgets that the logarithm of 0 is 0, where `2 ** 0 <= 0` is false. -/
def floorAtZero : String := "spec Log2Floor {
  function log(uint256 a) returns (uint256) {
    reverts_if msg.value != 0;
    ensures 2 ** result <= a;
  }
}"

/-- Off by one: for `a = 3` the logarithm is 1, and `3 + 1` is not below `2 ** 2`. -/
def floorTooStrong : String := "spec Log2Floor {
  function log(uint256 a) returns (uint256) {
    reverts_if msg.value != 0;
    ensures a + 1 < 2 ** (result + 1);
  }
}"

set_option maxHeartbeats 4000000 in
example : True := by
  fail_if_success have : Meets (logInterface "Log2Floor") floorCode floorAsCeil := by vc_meets
  fail_if_success have : Meets (logInterface "Log2Floor") floorCode floorAtZero := by vc_meets
  fail_if_success have : Meets (logInterface "Log2Floor") floorCode floorTooStrong := by vc_meets
  trivial

end RatsolTest.Log2
