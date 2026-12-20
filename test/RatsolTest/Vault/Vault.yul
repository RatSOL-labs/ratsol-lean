/// @use-src 0:"src/Vault.sol"
object "Vault_42" {
    code {
        {
            /// @src 0:313:651  "contract Vault {..."
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := datasize("Vault_42_deployed")
            codecopy(_1, dataoffset("Vault_42_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 0:"src/Vault.sol"
    object "Vault_42_deployed" {
        code {
            {
                /// @src 0:313:651  "contract Vault {..."
                let _1 := memoryguard(128)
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
                        mstore(0, /** @src 0:546:556  "msg.sender" */ caller())
                        /// @src 0:313:651  "contract Vault {..."
                        mstore(32, 0)
                        if /** @src 0:537:567  "balances[msg.sender] >= amount" */ lt(/** @src 0:313:651  "contract Vault {..." */ sload(keccak256(0, 64)), /** @src 0:537:567  "balances[msg.sender] >= amount" */ value_1)
                        /// @src 0:313:651  "contract Vault {..."
                        { revert(0, 0) }
                        mstore(0, /** @src 0:546:556  "msg.sender" */ caller())
                        /// @src 0:313:651  "contract Vault {..."
                        mstore(32, 0)
                        let dataSlot := keccak256(0, 64)
                        sstore(dataSlot, sub(sload(/** @src 0:602:632  "balances[msg.sender] -= amount" */ dataSlot), /** @src 0:313:651  "contract Vault {..." */ value_1))
                        return(0, 0)
                    }
                    case 0xd0e30db0 {
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        mstore(0, /** @src 0:439:449  "msg.sender" */ caller())
                        /// @src 0:313:651  "contract Vault {..."
                        mstore(0x20, 0)
                        let dataSlot_1 := keccak256(0, 64)
                        let _3 := sload(/** @src 0:430:463  "balances[msg.sender] += msg.value" */ dataSlot_1)
                        /// @src 0:313:651  "contract Vault {..."
                        let sum := add(_3, /** @src 0:454:463  "msg.value" */ callvalue())
                        /// @src 0:313:651  "contract Vault {..."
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
            }
        }
        data ".metadata" hex"a26469706673582212208ed0a8672d4bcb7ffa53dd58d4fc39d4be89a7ebfe795ddd954c6094c25944a264736f6c63430008270033"
    }
}
