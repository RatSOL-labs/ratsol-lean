/// @use-src 0:"Emits.sol"
object "Emits_135" {
    code {
        {
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := datasize("Emits_135_deployed")
            codecopy(_1, dataoffset("Emits_135_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 0:"Emits.sol"
    object "Emits_135_deployed" {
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
                        mstore(add(_1, 32), slt(_3, 0))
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
                        if iszero(iszero(_7))
                        {
                            let _8 := mload(64)
                            mstore(_8, _7)
                            log2(_8, 32, 0x075a2720282fdf622141dae0b048ef90a21a7e57c134c76912d19d006b3b3f6f, caller())
                        }
                        let diff := sub(_6, _7)
                        if gt(diff, _6)
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 36)
                        }
                        let _9 := mload(64)
                        mstore(_9, diff)
                        log3(_9, 32, 0x9def4e2802183d68ce90a6a226a2962b59298616c27165f12c4fbc5c84cdd778, caller(), _5)
                        return(0, 0)
                    }
                    case 0x97458d03 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value_5 := 0
                        value_5 := calldataload(4)
                        let _10 := and(value_5, 0xffffffffffffffffffffffffffffffff)
                        if iszero(eq(value_5, _10)) { revert(0, 0) }
                        let _11 := sload(0)
                        let sum := add(_11, _10)
                        if gt(_11, sum)
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 0x24)
                        }
                        sstore(0, sum)
                        if gt(sum, 0x0a)
                        {
                            let _12 := mload(64)
                            mstore(_12, sum)
                            log1(_12, 32, 0xe9d70de532a802234faecfefff413d0f23be341dc7100135c98c39accc97ec09)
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
                        return(0, 0)
                    }
                    case 0xdc433dec {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let memPos_1 := mload(64)
                        mstore(memPos_1, 0x01)
                        return(memPos_1, 32)
                    }
                    case 0xddca3f43 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _13 := sload(0)
                        let memPos_2 := mload(64)
                        mstore(memPos_2, _13)
                        return(memPos_2, 32)
                    }
                }
                revert(0, 0)
            }
        }
        data ".metadata" hex"a264697066735822122036ae84ecc84068f41b7214e252e33b5543d5dddca1cdfe55f83a2b270482a2fb64736f6c63430008270033"
    }
}
