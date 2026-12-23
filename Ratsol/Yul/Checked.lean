import EvmYul.Yul.YulNotation
import Ratsol.Yul.Exec
import Ratsol.Abi.Panic

/-!
# Checked arithmetic

Solidity 0.8 checks arithmetic unless it is in an `unchecked` block. For `x + y` on `uint256`,
`solc`'s optimized Yul is

```
let sum := add(x, y)
if gt(x, sum) { mstore(0, shl(224, 0x4e487b71)) mstore(4, 0x11) revert(0, 0x24) }
```

(or, when it is not inlined, a call of a Yul function `checked_add_uint256(x, y) -> sum` whose body
is the same with `sum := add(x, y)` assigning the return variable).

For `x - y`, `solc` emits `diff := sub(x, y)` and panics if `gt(diff, x)`. Symbolic execution leaves
these checks as conditions on numbers (`(x + y) % 2^256 < x`, `x < (x + (2^256 - y)) % 2^256`),
which `omega` decides from the bounds of the words.

- `exec_panicStores`: the two `mstore`s of the panic block, run by the interpreter from any state,
  leave memory from which `revert(0, 0x24)` returns `Panic(code)`'s encoding (`Ratsol.Abi.panicData`).
- `exec_panicBlock`: the whole panic block ends the call with `Revert`, whose revert data is
  `panicData code`.
-/

namespace Ratsol.Yul

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Abi

/-! ## The panic block -/

/-- The writes of `solc`'s panic with `code`: `mstore(0, shl(224, 0x4e487b71))`, `mstore(4, code)`. -/
def panicStores (code : Nat) : List Stmt :=
  [<s mstore(0, shl(224, 0x4e487b71)) >,
   .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 4), .Lit (.ofNat code)])]

/-- `solc`'s panic with `code`: the writes, then `revert(0, 0x24)`. -/
def panicBlock (code : Nat) : List Stmt := panicStores code ++ [<s revert(0, 0x24) >]

/-- With the overflow code, the block is the text `solc` emits, read by EVMYulLean's notation. -/
example : Stmt.Block (panicBlock panicOverflow)
    = <s { mstore(0, shl(224, 0x4e487b71)) mstore(4, 0x11) revert(0, 0x24) } > := rfl

/-- Running the panic writes from any state leaves memory from which `revert(0, 0x24)` returns
`panicData code`; nothing else changes. -/
theorem exec_panicStores (fuel : Nat) (shared : SharedState .Yul) (store : VarStore) (code : Nat) :
    ∃ shared', exec (fuel + 10) (.Block (panicStores code)) .none (.Ok shared store)
        = .ok (.Ok shared' store)
      ∧ shared'.toState = shared.toState
      ∧ (shared'.toMachineState.evmRevert (.ofNat 0) (.ofNat 0x24)).H_return = panicData code := by
  simp only [panicStores]
  yul_exec
  have h := panic_H_return shared.toMachineState code
  simp only [panicSelector] at h
  exact h

/-- The panic block ends the call with `Revert`, from any state, and its revert data is
`panicData code`. -/
theorem exec_panicBlock (fuel : Nat) (shared : SharedState .Yul) (store : VarStore) (code : Nat) :
    exec (fuel + 10) (.Block (panicBlock code)) .none (.Ok shared store)
      = .error (.Revert (panicData code)) := by
  simp only [panicBlock, panicStores, List.cons_append, List.nil_append]
  yul_exec
  have h := panic_H_return shared.toMachineState code
  simp only [panicSelector] at h
  rw [← h]
  rfl

end Ratsol.Yul
