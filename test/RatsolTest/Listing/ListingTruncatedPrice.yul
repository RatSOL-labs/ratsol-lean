/// @use-src 0:"src/mutants/ListingTruncatedPrice.sol"
object "ListingTruncatedPrice_115" {
    code {
        {
            /// @src 0:217:1078  "contract ListingTruncatedPrice {..."
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            sstore(/** @src 0:435:454  "seller = msg.sender" */ 0x00, /** @src 0:217:1078  "contract ListingTruncatedPrice {..." */ or(and(sload(/** @src 0:435:454  "seller = msg.sender" */ 0x00), /** @src 0:217:1078  "contract ListingTruncatedPrice {..." */ not(sub(shl(160, 1), 1))), /** @src 0:444:454  "msg.sender" */ caller()))
            /// @src 0:217:1078  "contract ListingTruncatedPrice {..."
            let _2 := datasize("ListingTruncatedPrice_115_deployed")
            codecopy(_1, dataoffset("ListingTruncatedPrice_115_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 0:"src/mutants/ListingTruncatedPrice.sol"
    object "ListingTruncatedPrice_115_deployed" {
        code {
            {
                /// @src 0:217:1078  "contract ListingTruncatedPrice {..."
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
                        let value := and(shr(64, sload(/** @src 0:332:355  "uint8 public extensions" */ 1)), /** @src 0:217:1078  "contract ListingTruncatedPrice {..." */ 0xff)
                        let memPos := mload(64)
                        mstore(memPos, value)
                        return(memPos, 32)
                    }
                    case 0x51f91066 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let value_1 := and(shl(152, sload(/** @src 0:361:378  "bytes4 public tag" */ 1)), /** @src 0:217:1078  "contract ListingTruncatedPrice {..." */ shl(224, 0xffffffff))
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
                        /// @src 0:662:705  "require(msg.sender == seller, \"not seller\")"
                        require_helper_stringliteral_e77c(/** @src 0:670:690  "msg.sender == seller" */ eq(/** @src 0:670:680  "msg.sender" */ caller(), /** @src 0:217:1078  "contract ListingTruncatedPrice {..." */ and(sload(0), sub(shl(160, 1), 1))))
                        let _3 := sload(/** @src 0:731:737  "expiry" */ 0x01)
                        /// @src 0:217:1078  "contract ListingTruncatedPrice {..."
                        if iszero(/** @src 0:723:737  "until > expiry" */ gt(/** @src 0:217:1078  "contract ListingTruncatedPrice {..." */ _2, and(_3, 0xffffffffffffffff)))
                        {
                            let memPtr := mload(64)
                            mstore(memPtr, shl(229, 4594637))
                            mstore(add(memPtr, 4), 32)
                            mstore(add(memPtr, 36), 9)
                            mstore(add(memPtr, 68), "not later")
                            revert(memPtr, 100)
                        }
                        let sum := add(and(shr(64, or(and(_3, not(0xffffffffffffffff)), _2)), 0xff), /** @src 0:731:737  "expiry" */ 0x01)
                        /// @src 0:217:1078  "contract ListingTruncatedPrice {..."
                        if gt(sum, 0xff)
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 0x24)
                        }
                        sstore(/** @src 0:731:737  "expiry" */ 0x01, /** @src 0:217:1078  "contract ListingTruncatedPrice {..." */ or(or(and(_3, not(0xffffffffffffffffff)), _2), and(shl(64, sum), 0xff0000000000000000)))
                        return(0, 0)
                    }
                    case 0x9d1afd47 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value0 := abi_decode_bytes4()
                        /// @src 0:883:926  "require(msg.sender == seller, \"not seller\")"
                        require_helper_stringliteral_e77c(/** @src 0:891:911  "msg.sender == seller" */ eq(/** @src 0:891:901  "msg.sender" */ caller(), /** @src 0:217:1078  "contract ListingTruncatedPrice {..." */ and(sload(0), sub(shl(160, 1), 1))))
                        let _4 := sload(1)
                        sstore(1, or(and(_4, not(0xffffffff000000000000000000)), and(and(shr(152, value0), 0xffffffff000000000000000000), 0xffffffff000000000000000000)))
                        sstore(/** @src 0:958:974  "terms = newTerms" */ 0x02, /** @src 0:217:1078  "contract ListingTruncatedPrice {..." */ calldataload(36))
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
                        let _6 := sload(/** @src 0:384:404  "bytes32 public terms" */ 2)
                        /// @src 0:217:1078  "contract ListingTruncatedPrice {..."
                        let memPos_3 := mload(64)
                        mstore(memPos_3, _6)
                        return(memPos_3, 32)
                    }
                    case 0xe184c9be {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let value_3 := and(sload(/** @src 0:306:326  "uint64 public expiry" */ 1), /** @src 0:217:1078  "contract ListingTruncatedPrice {..." */ 0xffffffffffffffff)
                        let memPos_4 := mload(64)
                        mstore(memPos_4, value_3)
                        return(memPos_4, 32)
                    }
                    case 0xf94630dc {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value_4 := calldataload(4)
                        let _7 := and(value_4, 0xffffffffffffffffffffffff)
                        if iszero(eq(value_4, _7)) { revert(0, 0) }
                        let _8 := sload(0)
                        let cleaned := and(_8, sub(shl(160, 1), 1))
                        /// @src 0:512:555  "require(msg.sender == seller, \"not seller\")"
                        require_helper_stringliteral_e77c(/** @src 0:520:540  "msg.sender == seller" */ eq(/** @src 0:520:530  "msg.sender" */ caller(), /** @src 0:520:540  "msg.sender == seller" */ cleaned))
                        /// @src 0:217:1078  "contract ListingTruncatedPrice {..."
                        let _9 := shr(160, _8)
                        let sum_1 := add(_9, _7)
                        if gt(_9, sum_1)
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
                        let value0_1 := abi_decode_bytes4()
                        let value_5 := and(shl(152, sload(/** @src 0:1061:1064  "tag" */ 0x01)), /** @src 0:217:1078  "contract ListingTruncatedPrice {..." */ shl(224, 0xffffffff))
                        let memPos_5 := mload(64)
                        mstore(memPos_5, /** @src 0:1061:1069  "tag == t" */ eq(/** @src 0:217:1078  "contract ListingTruncatedPrice {..." */ value_5, and(/** @src 0:1061:1069  "tag == t" */ value0_1, /** @src 0:217:1078  "contract ListingTruncatedPrice {..." */ shl(224, 0xffffffff))))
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
        data ".metadata" hex"a2646970667358221220580b52506761e13e17076050ed171310834bd93734f6cd3f14ff23aa28813c8464736f6c63430008270033"
    }
}
