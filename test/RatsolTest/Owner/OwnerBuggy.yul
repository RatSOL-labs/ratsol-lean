/// @use-src 0:"src/mutants/OwnerBuggy.sol"
object "OwnerBuggy_23" {
    code {
        {
            /// @src 0:123:311  "contract OwnerBuggy {..."
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            sstore(/** @src 0:200:218  "owner = msg.sender" */ 0x00, /** @src 0:123:311  "contract OwnerBuggy {..." */ or(and(sload(/** @src 0:200:218  "owner = msg.sender" */ 0x00), /** @src 0:123:311  "contract OwnerBuggy {..." */ not(sub(shl(160, 1), 1))), /** @src 0:208:218  "msg.sender" */ caller()))
            /// @src 0:123:311  "contract OwnerBuggy {..."
            let _2 := datasize("OwnerBuggy_23_deployed")
            codecopy(_1, dataoffset("OwnerBuggy_23_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 0:"src/mutants/OwnerBuggy.sol"
    object "OwnerBuggy_23_deployed" {
        code {
            {
                /// @src 0:123:311  "contract OwnerBuggy {..."
                let _1 := memoryguard(128)
                mstore(64, _1)
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x13af4035 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value := calldataload(4)
                        let _2 := and(value, sub(shl(160, 1), 1))
                        if iszero(eq(value, _2)) { revert(0, 0) }
                        sstore(0, or(and(sload(0), shl(160, 0xffffffffffffffffffffffff)), _2))
                        return(0, 0)
                    }
                    case 0x8da5cb5b {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        mstore(_1, and(sload(0), sub(shl(160, 1), 1)))
                        return(_1, 32)
                    }
                }
                revert(0, 0)
            }
        }
        data ".metadata" hex"a26469706673582212208afcc97ebd4bf5aff2c78a5b7411a5302e8a52d77fa3796897e27b76b5479c7264736f6c63430008270033"
    }
}
