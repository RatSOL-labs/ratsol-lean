/// @use-src 0:"src/mutants/VaultUncheckedDeposit.sol"
object "VaultUncheckedDeposit_42" {
    code {
        {
            /// @src 0:224:612  "contract VaultUncheckedDeposit {..."
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := datasize("VaultUncheckedDeposit_42_deployed")
            codecopy(_1, dataoffset("VaultUncheckedDeposit_42_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 0:"src/mutants/VaultUncheckedDeposit.sol"
    object "VaultUncheckedDeposit_42_deployed" {
        code {
            {
                /// @src 0:224:612  "contract VaultUncheckedDeposit {..."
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
                        mstore(0, /** @src 0:507:517  "msg.sender" */ caller())
                        /// @src 0:224:612  "contract VaultUncheckedDeposit {..."
                        mstore(32, 0)
                        if /** @src 0:498:528  "balances[msg.sender] >= amount" */ lt(/** @src 0:224:612  "contract VaultUncheckedDeposit {..." */ sload(keccak256(0, 64)), /** @src 0:498:528  "balances[msg.sender] >= amount" */ value_1)
                        /// @src 0:224:612  "contract VaultUncheckedDeposit {..."
                        { revert(0, 0) }
                        mstore(0, /** @src 0:507:517  "msg.sender" */ caller())
                        /// @src 0:224:612  "contract VaultUncheckedDeposit {..."
                        mstore(32, 0)
                        let dataSlot := keccak256(0, 64)
                        sstore(dataSlot, sub(sload(/** @src 0:563:593  "balances[msg.sender] -= amount" */ dataSlot), /** @src 0:224:612  "contract VaultUncheckedDeposit {..." */ value_1))
                        return(0, 0)
                    }
                    case 0xd0e30db0 {
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        mstore(0, /** @src 0:390:400  "msg.sender" */ caller())
                        /// @src 0:224:612  "contract VaultUncheckedDeposit {..."
                        mstore(0x20, 0)
                        let dataSlot_1 := keccak256(0, 64)
                        sstore(dataSlot_1, add(sload(/** @src 0:381:414  "balances[msg.sender] += msg.value" */ dataSlot_1), /** @src 0:405:414  "msg.value" */ callvalue()))
                        /// @src 0:224:612  "contract VaultUncheckedDeposit {..."
                        return(0, 0)
                    }
                }
                revert(0, 0)
            }
        }
        data ".metadata" hex"a2646970667358221220324311855af64e6e4084892a8675e834e87f1a8b4803c07d63c4da6a8646663464736f6c63430008270033"
    }
}
