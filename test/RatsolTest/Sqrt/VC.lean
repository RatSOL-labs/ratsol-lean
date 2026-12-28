import RatsolTest.Sqrt.Code
import Ratsol.VC.Meets

/-!
# `sqrt` by symbolic execution

`vc_meets` proves contracts that call `sqrt` with nothing written for each: a call of a function with
the proved definition is replaced by its result (`Ratsol.VC.Sqrt`). The specification language has no
root, and needs none: a specification says which squares the result lies between.

- `SqrtFloor`, rounded down, and `SqrtCeil`, rounded up;
- `SqrtPool`: the first liquidity of a pool, the root of a checked product, written to the storage.

Controls: a root rounded the other way, or a bound that is off by one, is not proved, and a function
with another body or another helper is not taken for the proved one.
-/

namespace RatsolTest.Sqrt

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Abi Ratsol.Layout Ratsol.Spec Ratsol.Yul.Sqrt

def rootInterface (contract : String) : Interface where
  contract := contract
  vars := []
  selectors := [("root(uint256)", 0xe56bf027)]
  unselected := []

def floorSpec : String := "spec SqrtFloor {
  function root(uint256 a) returns (uint256) {
    reverts_if msg.value != 0;
    ensures result * result <= a;
    ensures a < (result + 1) * (result + 1);
  }
}"

set_option maxHeartbeats 4000000 in
theorem floor_meets : Meets (rootInterface "SqrtFloor") floorCode floorSpec := by vc_meets

#assert_proved floor_meets

def ceilSpec : String := "spec SqrtCeil {
  function root(uint256 a) returns (uint256) {
    reverts_if msg.value != 0;
    ensures result * result >= a;
    ensures result == 0 || (result - 1) * (result - 1) < a;
  }
}"

set_option maxHeartbeats 4000000 in
theorem ceil_meets : Meets (rootInterface "SqrtCeil") ceilCode ceilSpec := by vc_meets

#assert_proved ceil_meets

def poolInterface : Interface where
  contract := "SqrtPool"
  vars := [⟨"supply", .uint 256⟩]
  selectors := [("open(uint256,uint256)", 0x4082de67), ("share(uint256)", 0xc3d9c4b4),
    ("supply()", 0x047fc9aa)]
  unselected := []

def poolSpec : String := "spec SqrtPool {
  function open(uint256 x, uint256 y) returns (uint256) {
    reverts_if msg.value != 0;
    reverts_if supply != 0;
    reverts_if x * y > type(uint256).max;
    ensures result * result <= x * y && x * y < (result + 1) * (result + 1);
    ensures supply == result;
  }
  function share(uint256 amount) returns (uint256) {
    reverts_if msg.value != 0;
    reverts_if supply == 0;
    ensures result == amount / supply;
    ensures supply == old(supply);
  }
  function supply() returns (uint256) { reverts_if msg.value != 0; ensures result == supply; }
}"

set_option maxHeartbeats 4000000 in
theorem pool_meets : Meets poolInterface poolCode poolSpec := by vc_meets

#assert_proved pool_meets

/-! ## Controls -/

/-- `ceilSpec` for the contract that rounds down. -/
def floorAsCeil : String := "spec SqrtFloor {
  function root(uint256 a) returns (uint256) {
    reverts_if msg.value != 0;
    ensures result * result >= a;
  }
}"

/-- Off by one: for `a = 3` the root is 1, and `3 + 1` is not below `2 * 2`. -/
def floorTooStrong : String := "spec SqrtFloor {
  function root(uint256 a) returns (uint256) {
    reverts_if msg.value != 0;
    ensures a + 1 < (result + 1) * (result + 1);
  }
}"

set_option maxHeartbeats 4000000 in
example : True := by
  fail_if_success have : Meets (rootInterface "SqrtFloor") floorCode floorAsCeil := by vc_meets
  fail_if_success have : Meets (rootInterface "SqrtFloor") floorCode floorTooStrong := by vc_meets
  trivial

/-- The functions of `code` that are taken for the proved `sqrt`, with their helpers. -/
def found (code : YulContract) : List (String × String) :=
  Ratsol.VC.sqrtForms code ["root", "fun_sqrt", "wrapping_div_uint256", "checked_div_uint256"]

#guard found floorCode == [("fun_sqrt", "wrapping_div_uint256")]
#guard found ceilCode == [("fun_sqrt", "wrapping_div_uint256")]
#guard found poolCode == [("fun_sqrt", "checked_div_uint256")]
-- a function whose body differs in one statement, or whose helper is another function
def replaced (name : String) (d : FunctionDefinition) : YulContract :=
  { floorCode with functions := floorCode.functions.insert name d }

#guard found (replaced "fun_sqrt" (sqrtDef "wrapping_div_uint256")) == found floorCode
#guard found (replaced "fun_sqrt"
  (.Def ["var_a"] ["var"] (smallCase ++ refinement "wrapping_div_uint256"))) == []
#guard found (replaced "wrapping_div_uint256" (.Def ["x", "y"] ["r"] [])) == []

end RatsolTest.Sqrt
