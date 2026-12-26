/// @use-src 0:"Allowance.sol"
object "Allowance_110" {
    code {
        {
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := datasize("Allowance_110_deployed")
            codecopy(_1, dataoffset("Allowance_110_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 0:"Allowance.sol"
    object "Allowance_110_deployed" {
        code {
            {
                let _1 := memoryguard(128)
                mstore(64, _1)
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x047fc9aa {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        mstore(_1, sload(2))
                        return(_1, 32)
                    }
                    case 0x095ea7b3 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value0 := abi_decode_t_address()
                        mstore(0, caller())
                        mstore(32, 1)
                        let dataSlot := keccak256(0, 64)
                        let dataSlot_1 := 0
                        mstore(0, and(value0, sub(shl(160, 1), 1)))
                        mstore(0x20, dataSlot)
                        dataSlot_1 := keccak256(0, 0x40)
                        sstore(dataSlot_1, calldataload(36))
                        let memPos := mload(64)
                        mstore(memPos, 1)
                        return(memPos, 32)
                    }
                    case 0x167c83ba {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value0_1 := abi_decode_t_address()
                        if iszero(eq(caller(), and(value0_1, sub(shl(160, 1), 1)))) { revert(0, 0) }
                        mstore(0, and(sload(3), sub(shl(160, 1), 1)))
                        mstore(32, 0x01)
                        let dataSlot_2 := keccak256(0, 64)
                        let dataSlot_3 := 0
                        mstore(0, and(value0_1, sub(shl(160, 1), 1)))
                        mstore(0x20, dataSlot_2)
                        dataSlot_3 := keccak256(0, 0x40)
                        sstore(dataSlot_3, 0)
                        return(0, 0)
                    }
                    case 0x23b872dd {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 96) { revert(0, 0) }
                        let value0_2 := abi_decode_t_address()
                        let value1 := abi_decode_address()
                        let value := calldataload(68)
                        let _2 := and(value0_2, sub(shl(160, 1), 1))
                        mstore(0, _2)
                        mstore(32, 1)
                        let dataSlot_4 := keccak256(0, 64)
                        let dataSlot_5 := 0
                        mstore(0, and(caller(), sub(shl(160, 1), 1)))
                        mstore(0x20, dataSlot_4)
                        dataSlot_5 := keccak256(0, 0x40)
                        sstore(dataSlot_5, checked_sub_uint256(sload(dataSlot_5), value))
                        mstore(0, _2)
                        mstore(32, 0)
                        let dataSlot_6 := keccak256(0, 64)
                        sstore(dataSlot_6, checked_sub_uint256(sload(dataSlot_6), value))
                        mstore(0, and(value1, sub(shl(160, 1), 1)))
                        mstore(32, 0)
                        let dataSlot_7 := keccak256(0, 64)
                        sstore(dataSlot_7, checked_add_uint256(sload(dataSlot_7), value))
                        let memPos_1 := mload(64)
                        mstore(memPos_1, 1)
                        return(memPos_1, 32)
                    }
                    case 0x27e235e3 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        mstore(0, and(abi_decode_t_address(), sub(shl(160, 1), 1)))
                        mstore(32, 0)
                        let _3 := sload(keccak256(0, 64))
                        let memPos_2 := mload(64)
                        mstore(memPos_2, _3)
                        return(memPos_2, 32)
                    }
                    case 0x522afaec {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value0_3 := abi_decode_t_address()
                        mstore(0, caller())
                        mstore(32, 1)
                        let dataSlot_8 := keccak256(0, 64)
                        let dataSlot_9 := 0
                        mstore(0, and(value0_3, sub(shl(160, 1), 1)))
                        mstore(0x20, dataSlot_8)
                        dataSlot_9 := keccak256(0, 0x40)
                        sstore(dataSlot_9, checked_add_uint256(sload(dataSlot_9), calldataload(36)))
                        return(0, 0)
                    }
                    case 0x8da5cb5b {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let value_1 := and(sload(3), sub(shl(160, 1), 1))
                        let memPos_3 := mload(64)
                        mstore(memPos_3, value_1)
                        return(memPos_3, 32)
                    }
                    case 0xdd62ed3e {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value0_4 := abi_decode_t_address()
                        let value1_1 := abi_decode_address()
                        mstore(0, and(value0_4, sub(shl(160, 1), 1)))
                        mstore(32, 1)
                        let dataSlot_10 := keccak256(0, 64)
                        let dataSlot_11 := 0
                        mstore(0, and(value1_1, sub(shl(160, 1), 1)))
                        mstore(0x20, dataSlot_10)
                        dataSlot_11 := keccak256(0, 0x40)
                        let _4 := sload(dataSlot_11)
                        let memPos_4 := mload(64)
                        mstore(memPos_4, _4)
                        return(memPos_4, 32)
                    }
                }
                revert(0, 0)
            }
            function abi_decode_t_address() -> value
            {
                value := calldataload(4)
                if iszero(eq(value, and(value, sub(shl(160, 1), 1)))) { revert(0, 0) }
            }
            function abi_decode_address() -> value
            {
                value := calldataload(36)
                if iszero(eq(value, and(value, sub(shl(160, 1), 1)))) { revert(0, 0) }
            }
            function checked_sub_uint256(x, y) -> diff
            {
                diff := sub(x, y)
                if gt(diff, x)
                {
                    mstore(0, shl(224, 0x4e487b71))
                    mstore(4, 0x11)
                    revert(0, 0x24)
                }
            }
            function checked_add_uint256(x, y) -> sum
            {
                sum := add(x, y)
                if gt(x, sum)
                {
                    mstore(0, shl(224, 0x4e487b71))
                    mstore(4, 0x11)
                    revert(0, 0x24)
                }
            }
        }
        data ".metadata" hex"a26469706673582212203de621d652a12f18daa6e915b1cbe28c2ceda80c5e1011708bf428e4761198e864736f6c63430008270033"
    }
}
