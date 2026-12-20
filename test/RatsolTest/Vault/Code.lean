import EvmYul.Yul.YulNotation
import Ratsol.Yul.Harness
import RatsolTest.Addresses

/-!
# Vault example: Yul code

Runtime Yul (`irOptimized`) of `src/Vault.sol` and `src/mutants/VaultBuggy.sol` in ratsol-examples,
produced by `solc` 0.8.39 with the settings in that repository's `foundry.toml`, with the same two
manual edits as the Owner example (`memoryguard(128)` replaced by `128`, comments removed).
`scripts/check_yul.py` checks that the code below still matches `solc`'s output.

`balances` is a `mapping(address => uint256)` at slot 0. `solc` computes the slot of `balances[a]` as
`mstore(0, a)`, `mstore(32, 0)`, `keccak256(0, 64)`: the hash of `a` and the mapping's slot, each as a
32-byte word.

The transaction harness (`txStateWith`, `contractAddr`) is `Ratsol.Yul.Harness`.
-/

namespace RatsolTest.Vault

open EvmYul EvmYul.Yul EvmYul.Yul.Ast

/-- Runtime object `Vault_42_deployed`, default optimizer sequence. -/
def vaultCode : YulContract :=
{ dispatcher := <s {
    let _1 := 128
    mstore(64, _1)
    if gt(calldatasize(), 3)
    {
        switch shr(224, calldataload(0))
        case 0x27e235e3 {
            if callvalue() { revert(0, 0) }
            if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
            let value := calldataload(4)
            let _2 := and(value, sub(shl(160, 1), 1))
            if iszero(eq(value, _2)) { revert(0, 0) }
            mstore(0, _2)
            mstore(32, 0)
            mstore(_1, sload(keccak256(0, 64)))
            return(_1, 32)
        }
        case 0x2e1a7d4d {
            if callvalue() { revert(0, 0) }
            if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
            let value_1 := calldataload(4)
            mstore(0, caller())
            mstore(32, 0)
            if lt(sload(keccak256(0, 64)), value_1)
            { revert(0, 0) }
            mstore(0, caller())
            mstore(32, 0)
            let dataSlot := keccak256(0, 64)
            sstore(dataSlot, sub(sload(dataSlot), value_1))
            return(0, 0)
        }
        case 0xd0e30db0 {
            if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
            mstore(0, caller())
            mstore(0x20, 0)
            let dataSlot_1 := keccak256(0, 64)
            let _3 := sload(dataSlot_1)
            let sum := add(_3, callvalue())
            if gt(_3, sum)
            {
                mstore(0, shl(224, 0x4e487b71))
                mstore(4, 0x11)
                revert(0, 0x24)
            }
            sstore(dataSlot_1, sum)
            return(0, 0)
        }
    }
    revert(0, 0)
  } >,
  functions := ∅ }

/-- Runtime object `VaultBuggy_32_deployed`: the mutant without the balance check. -/
def vaultBuggyCode : YulContract :=
{ dispatcher := <s {
    let _1 := 128
    mstore(64, _1)
    if gt(calldatasize(), 3)
    {
        switch shr(224, calldataload(0))
        case 0x27e235e3 {
            if callvalue() { revert(0, 0) }
            if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
            let value := calldataload(4)
            let _2 := and(value, sub(shl(160, 1), 1))
            if iszero(eq(value, _2)) { revert(0, 0) }
            mstore(0, _2)
            mstore(32, 0)
            mstore(_1, sload(keccak256(0, 64)))
            return(_1, 32)
        }
        case 0x2e1a7d4d {
            if callvalue() { revert(0, 0) }
            if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
            mstore(0, caller())
            mstore(32, 0)
            let dataSlot := keccak256(0, 64)
            sstore(dataSlot, sub(sload(dataSlot), calldataload(4)))
            return(0, 0)
        }
        case 0xd0e30db0 {
            if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
            mstore(0, caller())
            mstore(0x20, 0)
            let dataSlot_1 := keccak256(0, 64)
            let _3 := sload(dataSlot_1)
            let sum := add(_3, callvalue())
            if gt(_3, sum)
            {
                mstore(0, shl(224, 0x4e487b71))
                mstore(4, 0x11)
                revert(0, 0x24)
            }
            sstore(dataSlot_1, sum)
            return(0, 0)
        }
    }
    revert(0, 0)
  } >,
  functions := ∅ }

def selBalances : Nat := 0x27e235e3
def selWithdraw : Nat := 0x2e1a7d4d
def selDeposit : Nat := 0xd0e30db0

end RatsolTest.Vault
