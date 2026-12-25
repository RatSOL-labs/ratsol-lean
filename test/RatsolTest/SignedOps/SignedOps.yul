/// @use-src 0:"SignedOps.sol"
object "SignedOps_137" {
    code {
        {
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := datasize("SignedOps_137_deployed")
            codecopy(_1, dataoffset("SignedOps_137_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 0:"SignedOps.sol"
    object "SignedOps_137_deployed" {
        code {
            {
                mstore(64, memoryguard(128))
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x19e4afbd {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        sstore(0, checked_div_int256(sload(0), calldataload(4)))
                        return(0, 0)
                    }
                    case 0x1ea87eab {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        sstore(0, mod_int256(sload(0), calldataload(4)))
                        return(0, 0)
                    }
                    case 0x69b10a12 {
                        if callvalue() { revert(0, 0) }
                        let param, param_1 := abi_decode_int256t_int256(calldatasize())
                        sstore(0, checked_mul_int256(param, param_1))
                        return(0, 0)
                    }
                    case 0x879063e3 {
                        if callvalue() { revert(0, 0) }
                        let param_2, param_3 := abi_decode_int256t_int256(calldatasize())
                        sstore(0, checked_div_int256(param_2, param_3))
                        return(0, 0)
                    }
                    case 0x8acf5861 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        sstore(0, checked_mul_int256(sload(0), calldataload(4)))
                        return(0, 0)
                    }
                    case 0x8b69f251 {
                        if callvalue() { revert(0, 0) }
                        let param_4, param_5 := abi_decode_int256t_int256(calldatasize())
                        sstore(0, mod_int256(param_4, param_5))
                        return(0, 0)
                    }
                    case 0x911b80e5 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value0 := abi_decode_t_int24()
                        let _1 := checked_div_int24(value0, abi_decode_int24())
                        let value := and(sload(0x01), not(16777215))
                        sstore(0x01, or(value, and(16777215, _1)))
                        return(0, 0)
                    }
                    case 0x9c7b23e3 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value0_1 := abi_decode_t_int24()
                        let _2 := sload(0x01)
                        sstore(0x01, or(and(_2, not(16777215)), and(16777215, checked_mul_int24(signextend(2, _2), value0_1))))
                        return(0, 0)
                    }
                    case 0xa125d3e9 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value0_2 := abi_decode_t_int24()
                        let _3 := checked_mul_int24(value0_2, abi_decode_int24())
                        let value_1 := and(sload(0x01), not(16777215))
                        sstore(0x01, or(value_1, and(16777215, _3)))
                        return(0, 0)
                    }
                    case 0xab7b7da3 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value0_3 := abi_decode_t_int24()
                        let _4 := sload(0x01)
                        sstore(0x01, or(and(_4, not(16777215)), and(16777215, checked_div_int24(signextend(2, _4), value0_3))))
                        return(0, 0)
                    }
                    case 0xe3b21a7a {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let value_2 := signextend(2, sload(1))
                        let memPos := mload(64)
                        mstore(memPos, value_2)
                        return(memPos, 32)
                    }
                    case 0xe5f38a58 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _5 := sload(0)
                        let memPos_1 := mload(64)
                        mstore(memPos_1, _5)
                        return(memPos_1, 32)
                    }
                }
                revert(0, 0)
            }
            function abi_decode_int256t_int256(dataEnd) -> value0, value1
            {
                if slt(add(dataEnd, not(3)), 64) { revert(0, 0) }
                value0 := calldataload(4)
                value1 := calldataload(36)
            }
            function abi_decode_t_int24() -> value
            {
                value := calldataload(4)
                if iszero(eq(value, signextend(2, value))) { revert(0, 0) }
            }
            function abi_decode_int24() -> value
            {
                value := calldataload(36)
                if iszero(eq(value, signextend(2, value))) { revert(0, 0) }
            }
            function checked_div_int256(x, y) -> r
            {
                if iszero(y)
                {
                    mstore(0, shl(224, 0x4e487b71))
                    mstore(4, 0x12)
                    revert(0, 0x24)
                }
                if and(eq(x, shl(255, 1)), eq(y, not(0)))
                {
                    mstore(0, shl(224, 0x4e487b71))
                    mstore(4, 0x11)
                    revert(0, 0x24)
                }
                r := sdiv(x, y)
            }
            function mod_int256(x, y) -> r
            {
                if iszero(y)
                {
                    mstore(0, shl(224, 0x4e487b71))
                    mstore(4, 0x12)
                    revert(0, 0x24)
                }
                r := smod(x, y)
            }
            function checked_mul_int256(x, y) -> product
            {
                product := mul(x, y)
                if and(slt(x, 0), eq(y, shl(255, 1)))
                {
                    mstore(0, shl(224, 0x4e487b71))
                    mstore(4, 0x11)
                    revert(0, 0x24)
                }
                if iszero(or(iszero(x), eq(y, sdiv(product, x))))
                {
                    mstore(0, shl(224, 0x4e487b71))
                    mstore(4, 0x11)
                    revert(0, 0x24)
                }
            }
            function checked_div_int24(x, y) -> r
            {
                let x_1 := signextend(2, x)
                let y_1 := signextend(2, y)
                if iszero(y_1)
                {
                    mstore(0, shl(224, 0x4e487b71))
                    mstore(4, 0x12)
                    revert(0, 0x24)
                }
                if and(eq(x_1, not(8388607)), eq(y_1, not(0)))
                {
                    mstore(0, shl(224, 0x4e487b71))
                    mstore(4, 0x11)
                    revert(0, 0x24)
                }
                r := sdiv(x_1, y_1)
            }
            function checked_mul_int24(x, y) -> product
            {
                let product_raw := mul(signextend(2, x), signextend(2, y))
                product := signextend(2, product_raw)
                if iszero(eq(product, product_raw))
                {
                    mstore(0, shl(224, 0x4e487b71))
                    mstore(4, 0x11)
                    revert(0, 0x24)
                }
            }
        }
        data ".metadata" hex"a26469706673582212204723e2d082cde0056c4f26e72b505319922e63196fe84b37d346447a721f8d9e64736f6c63430008270033"
    }
}
