/// @use-src 0:"EmitsBuggy.sol"
object "EmitsBuggy_131" {
    code {
        {
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := datasize("EmitsBuggy_131_deployed")
            codecopy(_1, dataoffset("EmitsBuggy_131_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 0:"EmitsBuggy.sol"
    object "EmitsBuggy_131_deployed" {
        code {
            {
                let _1 := memoryguard(128)
                mstore(64, _1)
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x49ac321e {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 96) { revert(0, 0) }
                        let value := calldataload(4)
                        let _2 := and(value, shl(224, 0xffffffff))
                        if iszero(eq(value, _2)) { revert(0, 0) }
                        let value_1 := calldataload(36)
                        let _3 := signextend(7, value_1)
                        if iszero(eq(value_1, _3)) { revert(0, 0) }
                        let value_2 := calldataload(68)
                        let _4 := and(value_2, not(0xffffffffffffffffffffffff))
                        if iszero(eq(value_2, _4)) { revert(0, 0) }
                        mstore(_1, _3)
                        mstore(add(_1, 32), iszero(sgt(_3, 0)))
                        mstore(add(_1, 64), _4)
                        log2(_1, 96, 0x9b430620cfaaea1c2d2cefbc8ecf6ba73e872e23f9c7cc418d5fb02b33497b20, _2)
                        return(0, 0)
                    }
                    case 0x66dfd216 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value_3 := calldataload(4)
                        let _5 := and(value_3, sub(shl(160, 1), 1))
                        if iszero(eq(value_3, _5)) { revert(0, 0) }
                        let value_4 := 0
                        value_4 := calldataload(36)
                        let _6 := and(value_4, 0xffffffffffffffffffffffffffffffff)
                        if iszero(eq(value_4, _6)) { revert(0, 0) }
                        let _7 := sload(0)
                        if lt(_6, _7) { revert(0, 0) }
                        let diff := sub(_6, _7)
                        if gt(diff, _6)
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 36)
                        }
                        let _8 := mload(64)
                        mstore(_8, diff)
                        log3(_8, 32, 0x9def4e2802183d68ce90a6a226a2962b59298616c27165f12c4fbc5c84cdd778, caller(), _5)
                        return(0, 0)
                    }
                    case 0x97458d03 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value_5 := 0
                        value_5 := calldataload(4)
                        let _9 := and(value_5, 0xffffffffffffffffffffffffffffffff)
                        if iszero(eq(value_5, _9)) { revert(0, 0) }
                        let _10 := sload(0)
                        let sum := add(_10, _9)
                        if gt(_10, sum)
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 0x24)
                        }
                        sstore(0, sum)
                        if iszero(lt(sum, 0x0a))
                        {
                            let _11 := mload(64)
                            mstore(_11, sum)
                            log1(_11, 32, 0xe9d70de532a802234faecfefff413d0f23be341dc7100135c98c39accc97ec09)
                        }
                        let memPos := mload(64)
                        mstore(memPos, sum)
                        return(memPos, 32)
                    }
                    case 0xd826f88f {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        sstore(0, 0)
                        log1(0, 0, 0x6423db340205c829eeb91151b1c5d1dc6d7a2b8708b1621494e89ba90c87081e)
                        log1(0, 0, 0x6423db340205c829eeb91151b1c5d1dc6d7a2b8708b1621494e89ba90c87081e)
                        return(0, 0)
                    }
                    case 0xdc433dec {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _12 := mload(64)
                        log1(0, 0, 0x6423db340205c829eeb91151b1c5d1dc6d7a2b8708b1621494e89ba90c87081e)
                        mstore(_12, 0x01)
                        return(_12, 32)
                    }
                    case 0xddca3f43 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _13 := sload(0)
                        let memPos_1 := mload(64)
                        mstore(memPos_1, _13)
                        return(memPos_1, 32)
                    }
                }
                revert(0, 0)
            }
        }
        data ".metadata" hex"a2646970667358221220c1190954f86e6e27c5a1359f737a11cc8d61d41ce382f24c3db5f6430954ae9e64736f6c63430008270033"
    }
}
