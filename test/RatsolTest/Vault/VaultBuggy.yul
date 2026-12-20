/// @use-src 0:"src/mutants/VaultBuggy.sol"
object "VaultBuggy_32" {
    code {
        {
            /// @src 0:211:505  "contract VaultBuggy {..."
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := datasize("VaultBuggy_32_deployed")
            codecopy(_1, dataoffset("VaultBuggy_32_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 0:"src/mutants/VaultBuggy.sol"
    object "VaultBuggy_32_deployed" {
        code {
            {
                /// @src 0:211:505  "contract VaultBuggy {..."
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
                        mstore(0, /** @src 0:465:475  "msg.sender" */ caller())
                        /// @src 0:211:505  "contract VaultBuggy {..."
                        mstore(32, 0)
                        let dataSlot := keccak256(0, 64)
                        sstore(dataSlot, sub(sload(/** @src 0:456:486  "balances[msg.sender] -= amount" */ dataSlot), /** @src 0:211:505  "contract VaultBuggy {..." */ calldataload(4)))
                        return(0, 0)
                    }
                    case 0xd0e30db0 {
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        mstore(0, /** @src 0:342:352  "msg.sender" */ caller())
                        /// @src 0:211:505  "contract VaultBuggy {..."
                        mstore(0x20, 0)
                        let dataSlot_1 := keccak256(0, 64)
                        let _3 := sload(/** @src 0:333:366  "balances[msg.sender] += msg.value" */ dataSlot_1)
                        /// @src 0:211:505  "contract VaultBuggy {..."
                        let sum := add(_3, /** @src 0:357:366  "msg.value" */ callvalue())
                        /// @src 0:211:505  "contract VaultBuggy {..."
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
        data ".metadata" hex"a26469706673582212208d751c3c2d972b94f29d558644c693e2587bc14577406ad7ae80fb7d8f2cb62964736f6c63430008270033"
    }
}
