/// @use-src 0:"src/Range.sol"
object "Range_84" {
    code {
        {
            /// @src 0:423:997  "contract Range {..."
            let _1 := memoryguard(128)
            if callvalue() { revert(0, 0) }
            let programSize := datasize("Range_84")
            let argSize := sub(codesize(), programSize)
            let newFreePtr := add(_1, and(add(argSize, 31), not(31)))
            if or(gt(newFreePtr, sub(shl(64, 1), 1)), lt(newFreePtr, _1))
            {
                mstore(/** @src -1:-1:-1 */ 0, /** @src 0:423:997  "contract Range {..." */ shl(224, 0x4e487b71))
                mstore(4, 0x41)
                revert(/** @src -1:-1:-1 */ 0, /** @src 0:423:997  "contract Range {..." */ 0x24)
            }
            mstore(64, newFreePtr)
            codecopy(_1, programSize, argSize)
            if slt(sub(add(_1, argSize), _1), 32)
            {
                revert(/** @src -1:-1:-1 */ 0, 0)
            }
            /// @src 0:423:997  "contract Range {..."
            let value := mload(_1)
            let _2 := and(value, sub(shl(128, 1), 1))
            if iszero(eq(value, _2))
            {
                revert(/** @src -1:-1:-1 */ 0, 0)
            }
            /// @src 0:423:997  "contract Range {..."
            sstore(/** @src -1:-1:-1 */ 0, /** @src 0:423:997  "contract Range {..." */ or(_2, and(shl(128, value), not(sub(shl(128, 1), 1)))))
            sstore(/** @src 0:625:644  "keeper = msg.sender" */ 0x01, /** @src 0:423:997  "contract Range {..." */ or(and(sload(/** @src 0:625:644  "keeper = msg.sender" */ 0x01), /** @src 0:423:997  "contract Range {..." */ not(sub(shl(160, 1), 1))), /** @src 0:634:644  "msg.sender" */ caller()))
            /// @src 0:423:997  "contract Range {..."
            let _3 := mload(64)
            let _4 := datasize("Range_84_deployed")
            codecopy(_3, dataoffset("Range_84_deployed"), _4)
            return(_3, _4)
        }
    }
    /// @use-src 0:"src/Range.sol"
    object "Range_84_deployed" {
        code {
            {
                /// @src 0:423:997  "contract Range {..."
                let _1 := memoryguard(128)
                mstore(64, _1)
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x054f7d9c {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        mstore(_1, iszero(iszero(and(shr(160, sload(/** @src 0:520:538  "bool public frozen" */ 1)), /** @src 0:423:997  "contract Range {..." */ 0xff))))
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
                        let _4 := sload(/** @src 0:947:953  "keeper" */ 0x01)
                        /// @src 0:423:997  "contract Range {..."
                        if iszero(/** @src 0:933:953  "msg.sender == keeper" */ eq(/** @src 0:933:943  "msg.sender" */ caller(), /** @src 0:423:997  "contract Range {..." */ and(_4, sub(shl(160, 1), 1))))
                        {
                            let memPtr := mload(64)
                            mstore(memPtr, shl(229, 4594637))
                            mstore(add(memPtr, 4), 32)
                            mstore(add(memPtr, 36), 10)
                            mstore(add(memPtr, 68), "not keeper")
                            revert(memPtr, 100)
                        }
                        sstore(/** @src 0:947:953  "keeper" */ 0x01, /** @src 0:423:997  "contract Range {..." */ or(and(_4, not(shl(160, 255))), and(shl(160, _3), shl(160, 255))))
                        return(0, 0)
                    }
                    case 0x84a63757 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value_1 := calldataload(4)
                        let _5 := and(value_1, 0xffffffffffffffffffffffffffffffff)
                        if iszero(eq(value_1, _5)) { revert(0, 0) }
                        if iszero(/** @src 0:712:719  "!frozen" */ iszero(/** @src 0:423:997  "contract Range {..." */ and(shr(160, sload(/** @src 0:713:719  "frozen" */ 0x01)), /** @src 0:423:997  "contract Range {..." */ 0xff)))
                        {
                            let memPtr_1 := mload(64)
                            mstore(memPtr_1, shl(229, 4594637))
                            mstore(add(memPtr_1, 4), 32)
                            mstore(add(memPtr_1, 36), 6)
                            mstore(add(memPtr_1, 68), "frozen")
                            revert(memPtr_1, 100)
                        }
                        let _6 := sload(0)
                        let cleaned := and(_6, 0xffffffffffffffffffffffffffffffff)
                        /// @src 0:740:838  "if (x < low) {..."
                        switch /** @src 0:744:751  "x < low" */ lt(_5, cleaned)
                        case /** @src 0:740:838  "if (x < low) {..." */ 0 {
                            /// @src 0:791:838  "if (x > high) {..."
                            if /** @src 0:795:803  "x > high" */ gt(_5, /** @src 0:423:997  "contract Range {..." */ shr(128, _6))
                            /// @src 0:791:838  "if (x > high) {..."
                            {
                                /// @src 0:423:997  "contract Range {..."
                                sstore(0, or(cleaned, and(shl(128, value_1), not(0xffffffffffffffffffffffffffffffff))))
                            }
                        }
                        default /// @src 0:740:838  "if (x < low) {..."
                        {
                            /// @src 0:423:997  "contract Range {..."
                            sstore(0, or(and(sload(0), not(0xffffffffffffffffffffffffffffffff)), _5))
                        }
                        let _7 := sload(0)
                        if /** @src 0:854:865  "low <= high" */ gt(/** @src 0:423:997  "contract Range {..." */ and(_7, 0xffffffffffffffffffffffffffffffff), shr(128, _7))
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, /** @src 0:713:719  "frozen" */ 0x01)
                            /// @src 0:423:997  "contract Range {..."
                            revert(0, 0x24)
                        }
                        return(0, 0)
                    }
                    case 0xaced1661 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let value_2 := and(sload(/** @src 0:493:514  "address public keeper" */ 1), /** @src 0:423:997  "contract Range {..." */ sub(shl(160, 1), 1))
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
        data ".metadata" hex"a26469706673582212206f5860d5d31d37c46b9a7305bfbb589a22b54cd8afc5bcef83832ff9b6dd36e464736f6c63430008270033"
    }
}
