/// @use-src 0:"src/Owner.sol"
object "Owner_30" {
    code {
        {
            /// @src 0:64:285  "contract Owner {..."
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            sstore(/** @src 0:136:154  "owner = msg.sender" */ 0x00, /** @src 0:64:285  "contract Owner {..." */ or(and(sload(/** @src 0:136:154  "owner = msg.sender" */ 0x00), /** @src 0:64:285  "contract Owner {..." */ not(sub(shl(160, 1), 1))), /** @src 0:144:154  "msg.sender" */ caller()))
            /// @src 0:64:285  "contract Owner {..."
            let _2 := datasize("Owner_30_deployed")
            codecopy(_1, dataoffset("Owner_30_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 0:"src/Owner.sol"
    object "Owner_30_deployed" {
        code {
            {
                /// @src 0:64:285  "contract Owner {..."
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
                        let _3 := sload(0)
                        if iszero(/** @src 0:230:249  "msg.sender == owner" */ eq(/** @src 0:230:240  "msg.sender" */ caller(), /** @src 0:64:285  "contract Owner {..." */ and(_3, sub(shl(160, 1), 1)))) { revert(0, 0) }
                        sstore(0, or(and(_3, shl(160, 0xffffffffffffffffffffffff)), _2))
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
        data ".metadata" hex"a26469706673582212200bfca3132600c24ef512f5e332a1eb5522b67b637b353ec48361e8b059df926b64736f6c63430008270033"
    }
}
