import RatsolTest.MulDiv.Code
import Ratsol.VC.Meets

/-!
# `mulDiv` by symbolic execution

`vc_meets` proves contracts that call `mulDiv` against specifications that say `x * y / d`, with
nothing written for each: a call of a function with the proved definition is replaced by its result
(`Ratsol.VC.MulDiv`).

- `MulDivOnce`, rounded down, and `MulDivCeil`, rounded up;
- `MulDivShares`: the shares minted by a deposit, from the storage and with checked additions around
  the call.

Control: a quotient rounded the other way is not proved.
-/

namespace RatsolTest.MulDiv

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Abi Ratsol.Layout Ratsol.Spec

def quoteInterface (contract : String) : Interface where
  contract := contract
  vars := []
  selectors := [("quote(uint256,uint256,uint256)", 0xad615dec)]

def onceSpec : String := "spec MulDivOnce {
  function quote(uint256 x, uint256 y, uint256 d) returns (uint256) {
    reverts_if msg.value != 0;
    reverts_if d == 0;
    reverts_if x * y / d > type(uint256).max;
    ensures result == x * y / d;
  }
}"

set_option maxHeartbeats 4000000 in
theorem once_meets : Meets (quoteInterface "MulDivOnce") onceCode onceSpec := by vc_meets

#assert_proved once_meets

def ceilSpec : String := "spec MulDivCeil {
  function quote(uint256 x, uint256 y, uint256 d) returns (uint256) {
    reverts_if msg.value != 0;
    reverts_if d == 0;
    reverts_if x * y / d + (x * y % d == 0 ? 0 : 1) > type(uint256).max;
    ensures result == x * y / d + (x * y % d == 0 ? 0 : 1);
  }
}"

set_option maxHeartbeats 4000000 in
theorem ceil_meets : Meets (quoteInterface "MulDivCeil") ceilCode ceilSpec := by vc_meets

#assert_proved ceil_meets

def sharesInterface : Interface where
  contract := "MulDivShares"
  vars := [⟨"assets", .uint 256⟩, ⟨"shares", .uint 256⟩]
  selectors := [("deposit(uint256)", 0xb6b55f25), ("price()", 0xa035b1fe),
    ("assets()", 0x71a97305), ("shares()", 0x03314efa)]

def sharesSpec : String := "spec MulDivShares {
  function deposit(uint256 amount) returns (uint256) {
    reverts_if msg.value != 0;
    reverts_if shares + 1 > type(uint256).max || assets + 1 > type(uint256).max;
    reverts_if amount * (shares + 1) / (assets + 1) > type(uint256).max;
    reverts_if assets + amount > type(uint256).max;
    reverts_if shares + amount * (shares + 1) / (assets + 1) > type(uint256).max;
    ensures result == amount * (old(shares) + 1) / (old(assets) + 1);
    ensures assets == old(assets) + amount;
    ensures shares == old(shares) + result;
  }
  function price() returns (uint256) {
    reverts_if msg.value != 0;
    reverts_if shares == 0;
    ensures result == assets / shares;
    ensures (0 - result) / 3 == 0 - result / 3 && (0 - result) % 3 == 0 - result % 3;
    ensures assets == old(assets) && shares == old(shares);
  }
  function assets() returns (uint256) { reverts_if msg.value != 0; ensures result == assets; }
  function shares() returns (uint256) { reverts_if msg.value != 0; ensures result == shares; }
}"

set_option maxHeartbeats 4000000 in
theorem shares_meets : Meets sharesInterface sharesCode sharesSpec := by vc_meets

#assert_proved shares_meets

/-! ## Controls -/

/-- `onceSpec` for the contract that rounds up. -/
def floorSpec : String := "spec MulDivCeil {
  function quote(uint256 x, uint256 y, uint256 d) returns (uint256) {
    reverts_if msg.value != 0;
    reverts_if d == 0;
    reverts_if x * y / d > type(uint256).max;
    ensures result == x * y / d;
  }
}"

/--
error: vc_meets: could not prove that ceilCode meets the specification of MulDivCeil.

Each goal below is left open on one path through the code. Its hypotheses are the call (storage σ, caller, value, the arguments), the clause and the branch conditions on the path (vc_0, vc_1, …). `⊢ False` means that on this path the call does not do what the specification asks: if the hypotheses can all hold, they describe a counterexample.

quote(uint256,uint256,uint256): when reverts_if does not hold, the call must end normally, return a value of type uint256 and ensures must hold; 2 goals left open:
σ : Storage
caller : AccountAddress
value : ℕ
hvalue : value < 2 ^ 256
x : ℕ
hx : x < 2 ^ 256
y : ℕ
hy : y < 2 ^ 256
d : ℕ
hd : d < 2 ^ 256
vc_1 : ¬d = 0
vc_2 : x * y / d < 2 ^ 256
hnot_reverts_if : ¬(¬↑value = 0 ∨ ↑d = 0 ∨ 2 ^ 256 - 1 < ↑x * ↑y / ↑d)
vc_0 : value = 0
vc_3 : ¬d = 0
vc_4 : (x * y / d + if x * y % d % 2 ^ 256 = 0 then 0 else 1) % 2 ^ 256 < x * y / d % 2 ^ 256
⊢ False
σ : Storage
caller : AccountAddress
value : ℕ
hvalue : value < 2 ^ 256
x : ℕ
hx : x < 2 ^ 256
y : ℕ
hy : y < 2 ^ 256
d : ℕ
hd : d < 2 ^ 256
vc_1 : ¬d = 0
vc_2 : x * y / d < 2 ^ 256
hnot_reverts_if : ¬(¬↑value = 0 ∨ ↑d = 0 ∨ 2 ^ 256 - 1 < ↑x * ↑y / ↑d)
vc_0 : value = 0
vc_3 : ¬d = 0
vc_4 : ¬(x * y / d + if x * y % d % 2 ^ 256 = 0 then 0 else 1) % 2 ^ 256 < x * y / d % 2 ^ 256
vc_5 : ¬x * y % d % 2 ^ 256 = 0
⊢ ∃ res < 2 ^ 256,
    (UInt256.ofNat ((x * y / d + 1) % 2 ^ 256)).toByteArray = (UInt256.ofNat res).toByteArray ∧ ↑res = ↑x * ↑y / ↑d
-/
#guard_msgs in
set_option maxHeartbeats 4000000 in
example : Meets (quoteInterface "MulDivCeil") ceilCode floorSpec := by vc_meets

/-- The functions of `code` that are taken for a proved `mulDiv`, with their forms. -/
def found (code : YulContract) : List (String × Ratsol.VC.MulDivForm) :=
  Ratsol.VC.mulDivForms code ["fun_mulDiv", "wrapping_div_uint256", "checked_div_uint256"]

#guard found onceCode == [("fun_mulDiv", .general .params none none)]
#guard found twiceCode == [("fun_mulDiv", .general .params none (some "wrapping_div_uint256"))]
#guard found sharesCode == [("fun_mulDiv", .general .params none (some "checked_div_uint256"))]
#guard found constantCode == [("fun_mulDiv", .constant .params none (.even (.lit 10000) 4
  (.lit 0xbc01a36e2eb1c432ca57a786c226809d495182a9930be0ded288ce703afb7e91)))]

end RatsolTest.MulDiv
