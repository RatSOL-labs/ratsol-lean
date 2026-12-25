/// @use-src 0:"src/mutants/ListingWrongTag.sol"
object "ListingWrongTag_110" {
    code {
        {
            /// @src 0:230:1071  "contract ListingWrongTag {..."
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            sstore(/** @src 0:442:461  "seller = msg.sender" */ 0x00, /** @src 0:230:1071  "contract ListingWrongTag {..." */ or(and(sload(/** @src 0:442:461  "seller = msg.sender" */ 0x00), /** @src 0:230:1071  "contract ListingWrongTag {..." */ not(sub(shl(160, 1), 1))), /** @src 0:451:461  "msg.sender" */ caller()))
            /// @src 0:230:1071  "contract ListingWrongTag {..."
            let _2 := datasize("ListingWrongTag_110_deployed")
            codecopy(_1, dataoffset("ListingWrongTag_110_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 0:"src/mutants/ListingWrongTag.sol"
    object "ListingWrongTag_110_deployed" {
        code {
            {
                /// @src 0:230:1071  "contract ListingWrongTag {..."
                let _1 := memoryguard(128)
                mstore(64, _1)
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x08551a53 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        mstore(_1, and(sload(0), sub(shl(160, 1), 1)))
                        return(_1, 32)
                    }
                    case 0x24f159c2 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let value := and(shr(64, sload(/** @src 0:339:362  "uint8 public extensions" */ 1)), /** @src 0:230:1071  "contract ListingWrongTag {..." */ 0xff)
                        let memPos := mload(64)
                        mstore(memPos, value)
                        return(memPos, 32)
                    }
                    case 0x51f91066 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let value_1 := and(shl(152, sload(/** @src 0:368:385  "bytes4 public tag" */ 1)), /** @src 0:230:1071  "contract ListingWrongTag {..." */ shl(224, 0xffffffff))
                        let memPos_1 := mload(64)
                        mstore(memPos_1, value_1)
                        return(memPos_1, 32)
                    }
                    case 0x6c7709c0 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value_2 := calldataload(4)
                        let _2 := and(value_2, 0xffffffffffffffff)
                        if iszero(eq(value_2, _2)) { revert(0, 0) }
                        /// @src 0:645:688  "require(msg.sender == seller, \"not seller\")"
                        require_helper_stringliteral_e77c(/** @src 0:653:673  "msg.sender == seller" */ eq(/** @src 0:653:663  "msg.sender" */ caller(), /** @src 0:230:1071  "contract ListingWrongTag {..." */ and(sload(0), sub(shl(160, 1), 1))))
                        let _3 := sload(/** @src 0:714:720  "expiry" */ 0x01)
                        /// @src 0:230:1071  "contract ListingWrongTag {..."
                        if iszero(/** @src 0:706:720  "until > expiry" */ gt(/** @src 0:230:1071  "contract ListingWrongTag {..." */ _2, and(_3, 0xffffffffffffffff)))
                        {
                            let memPtr := mload(64)
                            mstore(memPtr, shl(229, 4594637))
                            mstore(add(memPtr, 4), 32)
                            mstore(add(memPtr, 36), 9)
                            mstore(add(memPtr, 68), "not later")
                            revert(memPtr, 100)
                        }
                        let sum := add(and(shr(64, or(and(_3, not(0xffffffffffffffff)), _2)), 0xff), /** @src 0:714:720  "expiry" */ 0x01)
                        /// @src 0:230:1071  "contract ListingWrongTag {..."
                        if gt(sum, 0xff)
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 0x24)
                        }
                        sstore(/** @src 0:714:720  "expiry" */ 0x01, /** @src 0:230:1071  "contract ListingWrongTag {..." */ or(or(and(_3, not(0xffffffffffffffffff)), _2), and(shl(64, sum), 0xff0000000000000000)))
                        return(0, 0)
                    }
                    case 0x9d1afd47 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        pop(abi_decode_bytes4())
                        let value_3 := calldataload(36)
                        /// @src 0:866:909  "require(msg.sender == seller, \"not seller\")"
                        require_helper_stringliteral_e77c(/** @src 0:874:894  "msg.sender == seller" */ eq(/** @src 0:874:884  "msg.sender" */ caller(), /** @src 0:230:1071  "contract ListingWrongTag {..." */ and(sload(0), sub(shl(160, 1), 1))))
                        let _4 := sload(1)
                        sstore(1, or(and(_4, not(0xffffffff000000000000000000)), and(and(shr(152, /** @src 0:925:941  "bytes4(newTerms)" */ value_3), /** @src 0:230:1071  "contract ListingWrongTag {..." */ 0xffffffff000000000000000000), 0xffffffff000000000000000000)))
                        sstore(/** @src 0:951:967  "terms = newTerms" */ 0x02, /** @src 0:230:1071  "contract ListingWrongTag {..." */ value_3)
                        return(0, 0)
                    }
                    case 0xa035b1fe {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _5 := shr(160, sload(0))
                        let memPos_2 := mload(64)
                        mstore(memPos_2, _5)
                        return(memPos_2, 32)
                    }
                    case 0xd5025625 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _6 := sload(/** @src 0:391:411  "bytes32 public terms" */ 2)
                        /// @src 0:230:1071  "contract ListingWrongTag {..."
                        let memPos_3 := mload(64)
                        mstore(memPos_3, _6)
                        return(memPos_3, 32)
                    }
                    case 0xe184c9be {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let value_4 := and(sload(/** @src 0:313:333  "uint64 public expiry" */ 1), /** @src 0:230:1071  "contract ListingWrongTag {..." */ 0xffffffffffffffff)
                        let memPos_4 := mload(64)
                        mstore(memPos_4, value_4)
                        return(memPos_4, 32)
                    }
                    case 0xf94630dc {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value_5 := calldataload(4)
                        let _7 := and(value_5, 0xffffffffffffffffffffffff)
                        if iszero(eq(value_5, _7)) { revert(0, 0) }
                        let _8 := sload(0)
                        let cleaned := and(_8, sub(shl(160, 1), 1))
                        /// @src 0:519:562  "require(msg.sender == seller, \"not seller\")"
                        require_helper_stringliteral_e77c(/** @src 0:527:547  "msg.sender == seller" */ eq(/** @src 0:527:537  "msg.sender" */ caller(), /** @src 0:527:547  "msg.sender == seller" */ cleaned))
                        /// @src 0:230:1071  "contract ListingWrongTag {..."
                        let sum_1 := add(shr(160, _8), _7)
                        if gt(sum_1, 0xffffffffffffffffffffffff)
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 0x24)
                        }
                        sstore(0, or(cleaned, and(shl(160, sum_1), shl(160, 0xffffffffffffffffffffffff))))
                        return(0, 0)
                    }
                    case 0xfd6200b6 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value0 := abi_decode_bytes4()
                        let value_6 := and(shl(152, sload(/** @src 0:1054:1057  "tag" */ 0x01)), /** @src 0:230:1071  "contract ListingWrongTag {..." */ shl(224, 0xffffffff))
                        let memPos_5 := mload(64)
                        mstore(memPos_5, /** @src 0:1054:1062  "tag == t" */ eq(/** @src 0:230:1071  "contract ListingWrongTag {..." */ value_6, and(/** @src 0:1054:1062  "tag == t" */ value0, /** @src 0:230:1071  "contract ListingWrongTag {..." */ shl(224, 0xffffffff))))
                        return(memPos_5, 32)
                    }
                }
                revert(0, 0)
            }
            function abi_decode_bytes4() -> value
            {
                value := calldataload(4)
                if iszero(eq(value, and(value, shl(224, 0xffffffff)))) { revert(0, 0) }
            }
            function require_helper_stringliteral_e77c(condition)
            {
                if iszero(condition)
                {
                    let memPtr := mload(64)
                    mstore(memPtr, shl(229, 4594637))
                    mstore(add(memPtr, 4), 32)
                    mstore(add(memPtr, 36), 10)
                    mstore(add(memPtr, 68), "not seller")
                    revert(memPtr, 100)
                }
            }
        }
        data ".metadata" hex"a2646970667358221220226bad0dfabf6c761533d22730287ef77520f76cf71b1a5d113d8ae237a8fdff64736f6c63430008270033"
    }
}
