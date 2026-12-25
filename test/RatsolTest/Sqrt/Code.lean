import Ratsol.Axioms
import Ratsol.Tactic.KernelRfl
import Ratsol.Yul.Elab
import Ratsol.Yul.Harness
import Ratsol.Yul.Sqrt

/-!
# `sqrt` in contracts compiled by `solc`

Contracts that use OpenZeppelin's `Math.sqrt` (`*.sol` in this directory), read from snapshots of
`solc`'s `irOptimized` output (`scripts/check_openzeppelin_yul.py` compares them with the compiler).
The kernel checks that each contract's function table holds the definition `Ratsol.Yul.Sqrt` is
about, so `call_sqrt` applies to them:

- `SqrtFloor` and `SqrtCeil`, with the division helper `wrapping_div_uint256`;
- `SqrtPool`, with `checked_div_uint256`.
-/

namespace RatsolTest.Sqrt

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Yul Ratsol.Yul.Sqrt

def floorYul : String := include_str "SqrtFloor.yul"
def floorCode : YulContract := yul_runtime% floorYul
theorem floorCode_read : readRuntime floorYul = .ok floorCode := by kernel_rfl

def ceilYul : String := include_str "SqrtCeil.yul"
def ceilCode : YulContract := yul_runtime% ceilYul
theorem ceilCode_read : readRuntime ceilYul = .ok ceilCode := by kernel_rfl

def poolYul : String := include_str "SqrtPool.yul"
def poolCode : YulContract := yul_runtime% poolYul
theorem poolCode_read : readRuntime poolYul = .ok poolCode := by kernel_rfl

/-! ## The definitions in the function tables -/

theorem floor_sqrt : HasSqrt floorCode "fun_sqrt" :=
  .byCall (helper := "wrapping_div_uint256") (by kernel_rfl) (by kernel_rfl)

theorem ceil_sqrt : HasSqrt ceilCode "fun_sqrt" :=
  .byCall (helper := "wrapping_div_uint256") (by kernel_rfl) (by kernel_rfl)

theorem pool_sqrt : HasSqrt poolCode "fun_sqrt" :=
  .byCall (helper := "checked_div_uint256") (by kernel_rfl) (by kernel_rfl)

/-! ## A call -/

/-- `fun_sqrt(a)`, from any storage, caller, value and calldata, returns `⌊√a⌋` and changes nothing. -/
theorem floor_call (σ : Storage) (caller : AccountAddress) (value : UInt256) (cd : ByteArray)
    (a : Nat) (ha : a < 2 ^ 256) :
    call 60 [.ofNat a] (some "fun_sqrt") .none (txStateWith floorCode σ caller value cd)
      = .ok (txStateWith floorCode σ caller value cd, [.ofNat a.sqrt]) := by
  obtain ⟨_, hf, hw⟩ := floor_sqrt
  exact call_sqrt 10 ha (RBTree.RBMap.find?_insert_of_eq _ (by simp)) hf hw

#assert_proved floor_call

/-! ## The interpreter

The theorem's statement and the interpreter agree on the numbers where a root is easy to get wrong:
squares, their neighbours, and the largest word. -/

/-- What the interpreter returns for `fun_sqrt(a)`. -/
def run (a : Nat) : Option Nat :=
  match call 60 [.ofNat a] (some "fun_sqrt") .none
      (txStateWith floorCode ∅ ⟨0, by decide⟩ ⟨0⟩ .empty) with
  | .ok (_, [r]) => some r.toNat
  | _ => none

#guard (List.range 70).all fun a => run a == some a.sqrt
#guard [2, 3, 10 ^ 9, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 127 + 1, 2 ^ 128 - 1].all fun r =>
  run (r * r - 1) == some (r - 1) && run (r * r) == some r && run (r * r + 1) == some r
#guard run (2 ^ 256 - 1) == some (2 ^ 128 - 1)

end RatsolTest.Sqrt
