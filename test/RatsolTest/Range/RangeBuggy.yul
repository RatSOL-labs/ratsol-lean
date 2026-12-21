/// @use-src 0:"src/mutants/RangeBuggy.sol"
object "RangeBuggy_80" {
    code {
        {
            /// @src 0:224:789  "contract RangeBuggy {..."
            let _1 := memoryguard(128)
            if callvalue() { revert(0, 0) }
            let programSize := datasize("RangeBuggy_80")
            let argSize := sub(codesize(), programSize)
            let newFreePtr := add(_1, and(add(argSize, 31), not(31)))
            if or(gt(newFreePtr, sub(shl(64, 1), 1)), lt(newFreePtr, _1))
            {
                mstore(/** @src -1:-1:-1 */ 0, /** @src 0:224:789  "contract RangeBuggy {..." */ shl(224, 0x4e487b71))
                mstore(4, 0x41)
                revert(/** @src -1:-1:-1 */ 0, /** @src 0:224:789  "contract RangeBuggy {..." */ 0x24)
            }
            mstore(64, newFreePtr)
            codecopy(_1, programSize, argSize)
            if slt(sub(add(_1, argSize), _1), 32)
            {
                revert(/** @src -1:-1:-1 */ 0, 0)
            }
            /// @src 0:224:789  "contract RangeBuggy {..."
            let value := mload(_1)
            let _2 := and(value, sub(shl(128, 1), 1))
            if iszero(eq(value, _2))
            {
                revert(/** @src -1:-1:-1 */ 0, 0)
            }
            /// @src 0:224:789  "contract RangeBuggy {..."
            sstore(/** @src -1:-1:-1 */ 0, /** @src 0:224:789  "contract RangeBuggy {..." */ or(_2, and(shl(128, value), not(sub(shl(128, 1), 1)))))
            sstore(/** @src 0:431:450  "keeper = msg.sender" */ 0x01, /** @src 0:224:789  "contract RangeBuggy {..." */ or(and(sload(/** @src 0:431:450  "keeper = msg.sender" */ 0x01), /** @src 0:224:789  "contract RangeBuggy {..." */ not(sub(shl(160, 1), 1))), /** @src 0:440:450  "msg.sender" */ caller()))
            /// @src 0:224:789  "contract RangeBuggy {..."
            let _3 := mload(64)
            let _4 := datasize("RangeBuggy_80_deployed")
            codecopy(_3, dataoffset("RangeBuggy_80_deployed"), _4)
            return(_3, _4)
        }
    }
    /// @use-src 0:"src/mutants/RangeBuggy.sol"
    object "RangeBuggy_80_deployed" {
        code {
            {
                /// @src 0:224:789  "contract RangeBuggy {..."
                let _1 := memoryguard(128)
                mstore(64, _1)
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x054f7d9c {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        mstore(_1, iszero(iszero(and(shr(160, sload(/** @src 0:326:344  "bool public frozen" */ 1)), /** @src 0:224:789  "contract RangeBuggy {..." */ 0xff))))
                        return(_1, 32)
                    }
                    case 0x713658f3 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _2 := shr(128, sload(0))
                        let memPos := mload(64)
                        mstore(memPos, _2)
                        return(memPos, 32)
                    }
                    case 0x7e932d32 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value := calldataload(4)
                        let _3 := iszero(iszero(value))
                        if iszero(eq(value, _3)) { revert(0, 0) }
                        let _4 := sload(/** @src 0:739:745  "keeper" */ 0x01)
                        /// @src 0:224:789  "contract RangeBuggy {..."
                        if iszero(/** @src 0:725:745  "msg.sender == keeper" */ eq(/** @src 0:725:735  "msg.sender" */ caller(), /** @src 0:224:789  "contract RangeBuggy {..." */ and(_4, sub(shl(160, 1), 1))))
                        {
                            let memPtr := mload(64)
                            mstore(memPtr, shl(229, 4594637))
                            mstore(add(memPtr, 4), 32)
                            mstore(add(memPtr, 36), 10)
                            mstore(add(memPtr, 68), "not keeper")
                            revert(memPtr, 100)
                        }
                        sstore(/** @src 0:739:745  "keeper" */ 0x01, /** @src 0:224:789  "contract RangeBuggy {..." */ or(and(_4, not(shl(160, 255))), and(shl(160, _3), shl(160, 255))))
                        return(0, 0)
                    }
                    case 0x84a63757 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value_1 := calldataload(4)
                        let _5 := and(value_1, 0xffffffffffffffffffffffffffffffff)
                        if iszero(eq(value_1, _5)) { revert(0, 0) }
                        if iszero(/** @src 0:518:525  "!frozen" */ iszero(/** @src 0:224:789  "contract RangeBuggy {..." */ and(shr(160, sload(/** @src 0:519:525  "frozen" */ 0x01)), /** @src 0:224:789  "contract RangeBuggy {..." */ 0xff)))
                        {
                            let memPtr_1 := mload(64)
                            mstore(memPtr_1, shl(229, 4594637))
                            mstore(add(memPtr_1, 4), 32)
                            mstore(add(memPtr_1, 36), 6)
                            mstore(add(memPtr_1, 68), "frozen")
                            revert(memPtr_1, 100)
                        }
                        let cleaned := and(sload(0), 0xffffffffffffffffffffffffffffffff)
                        /// @src 0:546:630  "if (x < low) {..."
                        switch /** @src 0:550:557  "x < low" */ lt(/** @src 0:224:789  "contract RangeBuggy {..." */ _5, /** @src 0:550:557  "x < low" */ cleaned)
                        case /** @src 0:546:630  "if (x < low) {..." */ 0 {
                            /// @src 0:224:789  "contract RangeBuggy {..."
                            sstore(0, or(cleaned, and(shl(128, value_1), not(0xffffffffffffffffffffffffffffffff))))
                        }
                        default /// @src 0:546:630  "if (x < low) {..."
                        {
                            /// @src 0:224:789  "contract RangeBuggy {..."
                            sstore(0, or(and(sload(0), not(0xffffffffffffffffffffffffffffffff)), _5))
                        }
                        let _6 := sload(0)
                        if /** @src 0:646:657  "low <= high" */ gt(/** @src 0:224:789  "contract RangeBuggy {..." */ and(_6, 0xffffffffffffffffffffffffffffffff), shr(128, _6))
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, /** @src 0:519:525  "frozen" */ 0x01)
                            /// @src 0:224:789  "contract RangeBuggy {..."
                            revert(0, 0x24)
                        }
                        return(0, 0)
                    }
                    case 0xaced1661 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let value_2 := and(sload(/** @src 0:299:320  "address public keeper" */ 1), /** @src 0:224:789  "contract RangeBuggy {..." */ sub(shl(160, 1), 1))
                        let memPos_1 := mload(64)
                        mstore(memPos_1, value_2)
                        return(memPos_1, 32)
                    }
                    case 0xc40de79a {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let value_3 := and(sload(0), 0xffffffffffffffffffffffffffffffff)
                        let memPos_2 := mload(64)
                        mstore(memPos_2, value_3)
                        return(memPos_2, 32)
                    }
                }
                revert(0, 0)
            }
        }
        data ".metadata" hex"a26469706673582212204890e9cce80eabe5e67f72163e2d825f4269ad5f328014cc13987dcc3e42ed7664736f6c63430008270033"
    }
}
