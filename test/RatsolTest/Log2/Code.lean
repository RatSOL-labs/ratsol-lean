import Ratsol.Axioms
import Ratsol.Tactic.KernelRfl
import Ratsol.Yul.Elab
import Ratsol.Yul.Harness

/-!
# `log2` in contracts compiled by `solc`

Contracts that use OpenZeppelin's `Math.log2` (`*.sol` in this directory), read from snapshots of
`solc`'s `irOptimized` output (`scripts/check_openzeppelin_yul.py` compares them with the compiler):

- `Log2Floor` and `Log2Ceil`, with one use each, which `solc` writes into the caller;
- `Log2Level`, with two uses, for which it keeps the function `fun_log2`.
-/

namespace RatsolTest.Log2

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Yul

def floorYul : String := include_str "Log2Floor.yul"
def floorCode : YulContract := yul_runtime% floorYul
theorem floorCode_read : readRuntime floorYul = .ok floorCode := by kernel_rfl

def ceilYul : String := include_str "Log2Ceil.yul"
def ceilCode : YulContract := yul_runtime% ceilYul
theorem ceilCode_read : readRuntime ceilYul = .ok ceilCode := by kernel_rfl

def levelYul : String := include_str "Log2Level.yul"
def levelCode : YulContract := yul_runtime% levelYul
theorem levelCode_read : readRuntime levelYul = .ok levelCode := by kernel_rfl

/-! ## The interpreter

`Nat.log2` and the interpreter agree at every power of two and its neighbours, where a logarithm is
easy to get wrong. -/

/-- What the interpreter returns for `fun_log2(a)`. -/
def run (a : Nat) : Option Nat :=
  match call 60 [.ofNat a] (some "fun_log2") .none
      (txStateWith levelCode ∅ ⟨0, by decide⟩ ⟨0⟩ .empty) with
  | .ok (_, [r]) => some r.toNat
  | _ => none

#guard (List.range 70).all fun a => run a == some a.log2
#guard (List.range 255).all fun i => let k := i + 1
  run (2 ^ k - 1) == some (k - 1) && run (2 ^ k) == some k && run (2 ^ k + 1) == some (Nat.log2 (2 ^ k + 1))
#guard run (2 ^ 256 - 1) == some 255

end RatsolTest.Log2
