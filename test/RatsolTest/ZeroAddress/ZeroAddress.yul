/// @use-src 0:"ZeroAddress.sol"
object "ZeroAddress_134" {
    code {
        {
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := datasize("ZeroAddress_134_deployed")
            codecopy(_1, dataoffset("ZeroAddress_134_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 0:"ZeroAddress.sol"
    object "ZeroAddress_134_deployed" {
        code {
            {
                mstore(64, memoryguard(128))
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x095ea7b3 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value0 := abi_decode_address()
                        if iszero(and(value0, sub(shl(160, 1), 1))) { revert(0, 0) }
                        mstore(0, caller())
                        mstore(32, 0x02)
                        let dataSlot := keccak256(0, 64)
                        let dataSlot_1 := 0
                        mstore(0, and(value0, sub(shl(160, 1), 1)))
                        mstore(0x20, dataSlot)
                        dataSlot_1 := keccak256(0, 0x40)
                        sstore(dataSlot_1, calldataload(36))
                        return(0, 0)
                    }
                    case 0x40c10f19 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value0_1 := abi_decode_address()
                        let value := calldataload(36)
                        let _1 := and(value0_1, sub(shl(160, 1), 1))
                        if iszero(_1) { revert(0, 0) }
                        mstore(0, _1)
                        mstore(32, 1)
                        let dataSlot_2 := keccak256(0, 64)
                        let _2 := sload(dataSlot_2)
                        let sum := add(_2, value)
                        if gt(_2, sum)
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 36)
                        }
                        sstore(dataSlot_2, sum)
                        let _3 := mload(64)
                        mstore(_3, value)
                        log3(_3, 32, 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, 0, _1)
                        return(0, 0)
                    }
                    case 0x42966c68 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value_1 := calldataload(4)
                        mstore(0, caller())
                        mstore(32, 1)
                        let dataSlot_3 := keccak256(0, 64)
                        let _4 := sload(dataSlot_3)
                        let diff := sub(_4, value_1)
                        if gt(diff, _4)
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 0x24)
                        }
                        sstore(dataSlot_3, diff)
                        let _5 := mload(64)
                        mstore(_5, value_1)
                        log3(_5, 32, 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, caller(), 0)
                        return(0, 0)
                    }
                    case 0x4ed9af4c {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        mstore(0, 0)
                        mstore(0x20, 0x01)
                        let _6 := sload(keccak256(0, 64))
                        let memPos := mload(64)
                        mstore(memPos, _6)
                        return(memPos, 0x20)
                    }
                    case 0x70a08231 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        mstore(0, and(abi_decode_address(), sub(shl(160, 1), 1)))
                        mstore(32, 1)
                        let _7 := sload(keccak256(0, 64))
                        let memPos_1 := mload(64)
                        mstore(memPos_1, _7)
                        return(memPos_1, 32)
                    }
                    case 0x8da5cb5b {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let value_2 := and(sload(0), sub(shl(160, 1), 1))
                        let memPos_2 := mload(64)
                        mstore(memPos_2, value_2)
                        return(memPos_2, 32)
                    }
                    case 0xb15be2f5 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _8 := sload(0)
                        if iszero(eq(caller(), and(_8, sub(shl(160, 1), 1)))) { revert(0, 0) }
                        sstore(0, and(_8, shl(160, 0xffffffffffffffffffffffff)))
                        return(0, 0)
                    }
                    case 0xdd62ed3e {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value0_2 := abi_decode_address()
                        let value_3 := 0
                        value_3 := calldataload(36)
                        if iszero(eq(value_3, and(value_3, sub(shl(160, 1), 1)))) { revert(0, 0) }
                        mstore(0, and(value0_2, sub(shl(160, 1), 1)))
                        mstore(32, 2)
                        let dataSlot_4 := keccak256(0, 64)
                        let dataSlot_5 := 0
                        mstore(0, and(value_3, sub(shl(160, 1), 1)))
                        mstore(0x20, dataSlot_4)
                        dataSlot_5 := keccak256(0, 0x40)
                        let _9 := sload(dataSlot_5)
                        let memPos_3 := mload(64)
                        mstore(memPos_3, _9)
                        return(memPos_3, 32)
                    }
                }
                revert(0, 0)
            }
            function abi_decode_address() -> value
            {
                value := calldataload(4)
                if iszero(eq(value, and(value, sub(shl(160, 1), 1)))) { revert(0, 0) }
            }
        }
        data ".metadata" hex"a2646970667358221220c71c5c65b958155c76f6e73b18cc14604235894a52d483ec307a883e42919d8b64736f6c63430008270033"
    }
}
