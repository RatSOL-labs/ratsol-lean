/// @use-src 0:"src/mutants/PositionBuggy.sol"
object "PositionBuggy_87" {
    code {
        {
            /// @src 0:156:781  "contract PositionBuggy {..."
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := sload(/** @src 0:307:326  "keeper = msg.sender" */ 0x01)
            /// @src 0:156:781  "contract PositionBuggy {..."
            sstore(/** @src 0:307:326  "keeper = msg.sender" */ 0x01, /** @src 0:156:781  "contract PositionBuggy {..." */ or(and(_2, not(sub(shl(208, 1), 0x01000000000000))), and(shl(48, /** @src 0:316:326  "msg.sender" */ caller()), /** @src 0:156:781  "contract PositionBuggy {..." */ sub(shl(208, 1), 0x01000000000000))))
            let _3 := datasize("PositionBuggy_87_deployed")
            codecopy(_1, dataoffset("PositionBuggy_87_deployed"), _3)
            return(_1, _3)
        }
    }
    /// @use-src 0:"src/mutants/PositionBuggy.sol"
    object "PositionBuggy_87_deployed" {
        code {
            {
                /// @src 0:156:781  "contract PositionBuggy {..."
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
                        let _2 := sload(/** @src 0:762:772  "tick += by" */ 0x01)
                        /// @src 0:156:781  "contract PositionBuggy {..."
                        let sum := add(signextend(2, _2), _1)
                        if or(sgt(sum, 0x7fffff), slt(sum, not(8388607)))
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 0x24)
                        }
                        sstore(/** @src 0:762:772  "tick += by" */ 0x01, /** @src 0:156:781  "contract PositionBuggy {..." */ or(and(_2, not(16777215)), and(16777215, sum)))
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
                        let value_1 := signextend(2, sload(/** @src 0:208:225  "int24 public tick" */ 1))
                        /// @src 0:156:781  "contract PositionBuggy {..."
                        let memPos_1 := mload(64)
                        mstore(memPos_1, value_1)
                        return(memPos_1, 32)
                    }
                    case 0x5d0f3959 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value_2 := calldataload(4)
                        /// @src 0:388:431  "require(msg.sender == keeper, \"not keeper\")"
                        require_helper_stringliteral_1737(/** @src 0:396:416  "msg.sender == keeper" */ eq(/** @src 0:396:406  "msg.sender" */ caller(), /** @src 0:156:781  "contract PositionBuggy {..." */ and(shr(48, sload(1)), sub(shl(160, 1), 1))))
                        /// @src 0:441:468  "if (delta > 0) pnl += delta"
                        if /** @src 0:445:454  "delta > 0" */ sgt(value_2, /** @src 0:156:781  "contract PositionBuggy {..." */ 0)
                        /// @src 0:441:468  "if (delta > 0) pnl += delta"
                        {
                            /// @src 0:156:781  "contract PositionBuggy {..."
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
                        }
                        return(0, 0)
                    }
                    case 0xa67c8e8e {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value_3 := calldataload(4)
                        /// @src 0:528:571  "require(msg.sender == keeper, \"not keeper\")"
                        require_helper_stringliteral_1737(/** @src 0:536:556  "msg.sender == keeper" */ eq(/** @src 0:536:546  "msg.sender" */ caller(), /** @src 0:156:781  "contract PositionBuggy {..." */ and(shr(48, sload(1)), sub(shl(160, 1), 1))))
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
                        let value_4 := and(shr(48, sload(/** @src 0:255:276  "address public keeper" */ 1)), /** @src 0:156:781  "contract PositionBuggy {..." */ sub(shl(160, 1), 1))
                        let memPos_2 := mload(64)
                        mstore(memPos_2, value_4)
                        return(memPos_2, 32)
                    }
                    case 0xb951486d {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let value_5 := signextend(2, shr(24, sload(/** @src 0:231:249  "int24 public lower" */ 1)))
                        /// @src 0:156:781  "contract PositionBuggy {..."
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
                        let _10 := sload(/** @src 0:665:670  "lower" */ 0x01)
                        /// @src 0:156:781  "contract PositionBuggy {..."
                        if /** @src 0:659:670  "to >= lower" */ slt(/** @src 0:156:781  "contract PositionBuggy {..." */ _9, signextend(2, shr(24, _10)))
                        {
                            let memPtr := mload(64)
                            mstore(memPtr, shl(229, 4594637))
                            mstore(add(memPtr, 4), 32)
                            mstore(add(memPtr, 36), 11)
                            mstore(add(memPtr, 68), "below lower")
                            revert(memPtr, 100)
                        }
                        sstore(/** @src 0:665:670  "lower" */ 0x01, /** @src 0:156:781  "contract PositionBuggy {..." */ or(and(_10, not(16777215)), and(16777215, value_6)))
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
        data ".metadata" hex"a2646970667358221220b24721e211493a515e62b1ec4f6ec2a04b32a2971b336b5689e7c2f09ff5471564736f6c63430008270033"
    }
}
