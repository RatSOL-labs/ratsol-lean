/// @use-src 0:"Events.sol"
object "Events_203" {
    code {
        {
            let _1 := memoryguard(128)
            if callvalue() { revert(0, 0) }
            let programSize := datasize("Events_203")
            let argSize := sub(codesize(), programSize)
            let newFreePtr := add(_1, and(add(argSize, 31), not(31)))
            if or(gt(newFreePtr, sub(shl(64, 1), 1)), lt(newFreePtr, _1))
            {
                mstore(0, shl(224, 0x4e487b71))
                mstore(4, 0x41)
                revert(0, 0x24)
            }
            mstore(64, newFreePtr)
            codecopy(_1, programSize, argSize)
            if slt(sub(add(_1, argSize), _1), 32) { revert(0, 0) }
            let value := mload(_1)
            let _2 := sload(0x02)
            sstore(0x02, or(and(_2, not(sub(shl(168, 1), 256))), and(shl(8, caller()), sub(shl(168, 1), 256))))
            sstore(1, value)
            let _3 := mload(64)
            mstore(_3, value)
            log3(_3, 32, 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, 0, caller())
            mstore(0, caller())
            mstore(32, 0)
            sstore(keccak256(0, 64), value)
            let _4 := mload(64)
            let _5 := datasize("Events_203_deployed")
            codecopy(_4, dataoffset("Events_203_deployed"), _5)
            return(_4, _5)
        }
    }
    /// @use-src 0:"Events.sol"
    object "Events_203_deployed" {
        code {
            {
                mstore(64, memoryguard(128))
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x02329a29 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value := calldataload(4)
                        let _1 := iszero(iszero(value))
                        if iszero(eq(value, _1)) { revert(0, 0) }
                        let _2 := sload(0x02)
                        require_helper_stringliteral_09ee(eq(caller(), and(shr(8, _2), sub(shl(160, 1), 1))))
                        sstore(0x02, or(and(_2, not(255)), and(_1, 255)))
                        let _3 := mload(64)
                        mstore(_3, _1)
                        log1(_3, 32, 0x0e2fb031ee032dc02d8011dc50b816eb450cf856abd8261680dac74f72165bd2)
                        return(0, 0)
                    }
                    case 0x047fc9aa {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _4 := sload(1)
                        let memPos := mload(64)
                        mstore(memPos, _4)
                        return(memPos, 32)
                    }
                    case 0x27e235e3 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        mstore(0, and(abi_decode_address(), sub(shl(160, 1), 1)))
                        mstore(32, 0)
                        let _5 := sload(keccak256(0, 64))
                        let memPos_1 := mload(64)
                        mstore(memPos_1, _5)
                        return(memPos_1, 32)
                    }
                    case 0x5c975abb {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let value_1 := and(sload(2), 0xff)
                        let memPos_2 := mload(64)
                        mstore(memPos_2, iszero(iszero(value_1)))
                        return(memPos_2, 32)
                    }
                    case 0x773acdef {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let _6 := mload(64)
                        mstore(_6, calldataload(4))
                        log0(_6, 32)
                        return(0, 0)
                    }
                    case 0x8da5cb5b {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let value_2 := and(shr(8, sload(2)), sub(shl(160, 1), 1))
                        let memPos_3 := mload(64)
                        mstore(memPos_3, value_2)
                        return(memPos_3, 32)
                    }
                    case 0xa9059cbb {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value0 := abi_decode_address()
                        let value_3 := calldataload(36)
                        let _7 := mload(64)
                        mstore(_7, value_3)
                        log2(_7, 32, 0x1e4109814b4fb1210f81ef6540a9bf7e5834ff79536859d16d6398f0e417c44f, caller())
                        if iszero(iszero(and(sload(0x02), 0xff)))
                        {
                            let memPtr := mload(64)
                            mstore(memPtr, shl(229, 4594637))
                            mstore(add(memPtr, 4), 32)
                            mstore(add(memPtr, 36), 6)
                            mstore(add(memPtr, 68), "paused")
                            revert(memPtr, 100)
                        }
                        mstore(0, caller())
                        mstore(32, 0)
                        let dataSlot := keccak256(0, 64)
                        let _8 := sload(dataSlot)
                        let diff := sub(_8, value_3)
                        if gt(diff, _8)
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 36)
                        }
                        sstore(dataSlot, diff)
                        let _9 := and(value0, sub(shl(160, 1), 1))
                        let _10 := mload(64)
                        mstore(_10, value_3)
                        log3(_10, 32, 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, caller(), _9)
                        mstore(0, _9)
                        mstore(32, 0)
                        let dataSlot_1 := keccak256(0, 64)
                        let _11 := sload(dataSlot_1)
                        let sum := add(_11, value_3)
                        if gt(_11, sum)
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 36)
                        }
                        sstore(dataSlot_1, sum)
                        mstore(0, caller())
                        mstore(32, 0)
                        let _12 := sload(keccak256(0, 64))
                        mstore(0, _9)
                        mstore(32, 0)
                        let _13 := sload(keccak256(0, 64))
                        let _14 := mload(64)
                        mstore(_14, _12)
                        mstore(add(_14, 32), _13)
                        log4(_14, 64, 0x1664c01c1ce56f52982f64f605422c3dc88f4ca81febb30847e5c81ee9658dd5, caller(), _9, value_3)
                        let memPos_4 := mload(64)
                        mstore(memPos_4, 1)
                        return(memPos_4, 32)
                    }
                    case 0xf2fde38b {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value0_1 := abi_decode_address()
                        let _15 := sload(0x02)
                        let value_4 := and(shr(8, _15), sub(shl(160, 1), 1))
                        require_helper_stringliteral_09ee(eq(caller(), value_4))
                        let _16 := and(value0_1, sub(shl(160, 1), 1))
                        let _17 := mload(64)
                        log3(0, 0, 0x8be0079c531659141344cd1fd0a4f28419497f9722a3daafe3b4186f6b6457e0, value_4, _16)
                        sstore(0x02, or(and(_15, not(sub(shl(168, 1), 256))), and(shl(8, value0_1), sub(shl(168, 1), 256))))
                        mstore(0, _16)
                        mstore(32, 0)
                        mstore(_17, sload(keccak256(0, 64)))
                        return(_17, 32)
                    }
                }
                revert(0, 0)
            }
            function abi_decode_address() -> value
            {
                value := calldataload(4)
                if iszero(eq(value, and(value, sub(shl(160, 1), 1)))) { revert(0, 0) }
            }
            function require_helper_stringliteral_09ee(condition)
            {
                if iszero(condition)
                {
                    let memPtr := mload(64)
                    mstore(memPtr, shl(229, 4594637))
                    mstore(add(memPtr, 4), 32)
                    mstore(add(memPtr, 36), 13)
                    mstore(add(memPtr, 68), "not the owner")
                    revert(memPtr, 100)
                }
            }
        }
        data ".metadata" hex"a2646970667358221220e9f453bf6279e9fcb8a60a257e09ec7b7deb30f2fb124437ca8c34a900fe116f64736f6c63430008270033"
    }
}
