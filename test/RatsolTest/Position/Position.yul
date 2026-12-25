/// @use-src 0:"src/Position.sol"
object "Position_83" {
    code {
        {
            /// @src 0:466:1071  "contract Position {..."
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := sload(/** @src 0:612:631  "keeper = msg.sender" */ 0x01)
            /// @src 0:466:1071  "contract Position {..."
            sstore(/** @src 0:612:631  "keeper = msg.sender" */ 0x01, /** @src 0:466:1071  "contract Position {..." */ or(and(_2, not(sub(shl(208, 1), 0x01000000000000))), and(shl(48, /** @src 0:621:631  "msg.sender" */ caller()), /** @src 0:466:1071  "contract Position {..." */ sub(shl(208, 1), 0x01000000000000))))
            let _3 := datasize("Position_83_deployed")
            codecopy(_1, dataoffset("Position_83_deployed"), _3)
            return(_1, _3)
        }
    }
    /// @use-src 0:"src/Position.sol"
    object "Position_83_deployed" {
        code {
            {
                /// @src 0:466:1071  "contract Position {..."
                mstore(64, memoryguard(128))
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x0137ad09 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value := calldataload(4)
                        let _1 := signextend(2, value)
                        if iszero(eq(value, _1)) { revert(0, 0) }
                        let _2 := sload(/** @src 0:1052:1062  "tick += by" */ 0x01)
                        /// @src 0:466:1071  "contract Position {..."
                        let sum := add(signextend(2, _2), _1)
                        if or(sgt(sum, 0x7fffff), slt(sum, not(8388607)))
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 0x24)
                        }
                        sstore(/** @src 0:1052:1062  "tick += by" */ 0x01, /** @src 0:466:1071  "contract Position {..." */ or(and(_2, not(16777215)), and(16777215, sum)))
                        return(0, 0)
                    }
                    case 0x3056f68b {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _3 := sload(0)
                        let memPos := mload(64)
                        mstore(memPos, _3)
                        return(memPos, 32)
                    }
                    case 0x3eaf5d9f {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let value_1 := signextend(2, sload(/** @src 0:513:530  "int24 public tick" */ 1))
                        /// @src 0:466:1071  "contract Position {..."
                        let memPos_1 := mload(64)
                        mstore(memPos_1, value_1)
                        return(memPos_1, 32)
                    }
                    case 0x5d0f3959 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value_2 := calldataload(4)
                        /// @src 0:693:736  "require(msg.sender == keeper, \"not keeper\")"
                        require_helper_stringliteral_1737(/** @src 0:701:721  "msg.sender == keeper" */ eq(/** @src 0:701:711  "msg.sender" */ caller(), /** @src 0:466:1071  "contract Position {..." */ and(shr(48, sload(1)), sub(shl(160, 1), 1))))
                        let _4 := sload(0)
                        let sum_1 := add(_4, value_2)
                        let _5 := slt(sum_1, value_2)
                        let _6 := slt(_4, 0)
                        if or(and(iszero(_6), _5), and(_6, iszero(_5)))
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 0x24)
                        }
                        sstore(0, sum_1)
                        return(0, 0)
                    }
                    case 0xa67c8e8e {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value_3 := calldataload(4)
                        /// @src 0:818:861  "require(msg.sender == keeper, \"not keeper\")"
                        require_helper_stringliteral_1737(/** @src 0:826:846  "msg.sender == keeper" */ eq(/** @src 0:826:836  "msg.sender" */ caller(), /** @src 0:466:1071  "contract Position {..." */ and(shr(48, sload(1)), sub(shl(160, 1), 1))))
                        let _7 := sload(0)
                        let diff := sub(_7, value_3)
                        let _8 := slt(value_3, 0)
                        if or(and(iszero(_8), sgt(diff, _7)), and(_8, slt(diff, _7)))
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 0x24)
                        }
                        sstore(0, diff)
                        return(0, 0)
                    }
                    case 0xaced1661 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let value_4 := and(shr(48, sload(/** @src 0:560:581  "address public keeper" */ 1)), /** @src 0:466:1071  "contract Position {..." */ sub(shl(160, 1), 1))
                        let memPos_2 := mload(64)
                        mstore(memPos_2, value_4)
                        return(memPos_2, 32)
                    }
                    case 0xb951486d {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let value_5 := signextend(2, shr(24, sload(/** @src 0:536:554  "int24 public lower" */ 1)))
                        /// @src 0:466:1071  "contract Position {..."
                        let memPos_3 := mload(64)
                        mstore(memPos_3, value_5)
                        return(memPos_3, 32)
                    }
                    case 0xc504815e {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value_6 := calldataload(4)
                        let _9 := signextend(2, value_6)
                        if iszero(eq(value_6, _9)) { revert(0, 0) }
                        let _10 := sload(/** @src 0:955:960  "lower" */ 0x01)
                        /// @src 0:466:1071  "contract Position {..."
                        if /** @src 0:949:960  "to >= lower" */ slt(/** @src 0:466:1071  "contract Position {..." */ _9, signextend(2, shr(24, _10)))
                        {
                            let memPtr := mload(64)
                            mstore(memPtr, shl(229, 4594637))
                            mstore(add(memPtr, 4), 32)
                            mstore(add(memPtr, 36), 11)
                            mstore(add(memPtr, 68), "below lower")
                            revert(memPtr, 100)
                        }
                        sstore(/** @src 0:955:960  "lower" */ 0x01, /** @src 0:466:1071  "contract Position {..." */ or(and(_10, not(16777215)), and(16777215, value_6)))
                        return(0, 0)
                    }
                }
                revert(0, 0)
            }
            function require_helper_stringliteral_1737(condition)
            {
                if iszero(condition)
                {
                    let memPtr := mload(64)
                    mstore(memPtr, shl(229, 4594637))
                    mstore(add(memPtr, 4), 32)
                    mstore(add(memPtr, 36), 10)
                    mstore(add(memPtr, 68), "not keeper")
                    revert(memPtr, 100)
                }
            }
        }
        data ".metadata" hex"a2646970667358221220b6a0010cae4fd47f9f197253b715f9bdd978e13fab54c4849ca23eedc991c78964736f6c63430008270033"
    }
}
