/// @use-src 3:"MulDivRates.sol"
object "MulDivRates_3566" {
    code {
        {
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := datasize("MulDivRates_3566_deployed")
            codecopy(_1, dataoffset("MulDivRates_3566_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 0:"@openzeppelin/contracts/utils/Panic.sol", 1:"@openzeppelin/contracts/utils/math/Math.sol", 2:"@openzeppelin/contracts/utils/math/SafeCast.sol", 3:"MulDivRates.sol"
    object "MulDivRates_3566_deployed" {
        code {
            {
                mstore(64, memoryguard(128))
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x487a2395 {
                        if callvalue() { revert(0, 0) }
                        let param, param_1 := abi_decode_uint256t_uint256(calldatasize())
                        let ret := fun_mulDiv_762(param, param_1)
                        let memPos := mload(64)
                        mstore(memPos, ret)
                        return(memPos, 32)
                    }
                    case 0x53c48e9f {
                        if callvalue() { revert(0, 0) }
                        let param_2, param_3 := abi_decode_uint256t_uint256(calldatasize())
                        let ret_1 := fun_mulDiv_764(param_2, param_3)
                        let memPos_1 := mload(64)
                        mstore(memPos_1, ret_1)
                        return(memPos_1, 32)
                    }
                    case 0x55eafa48 {
                        if callvalue() { revert(0, 0) }
                        let param_4, param_5 := abi_decode_uint256t_uint256(calldatasize())
                        let ret_2 := fun_mulDiv_766(param_4, param_5)
                        let memPos_2 := mload(64)
                        mstore(memPos_2, ret_2)
                        return(memPos_2, 32)
                    }
                    case 0x6e69f38c {
                        if callvalue() { revert(0, 0) }
                        let param_6, param_7 := abi_decode_uint256t_uint256(calldatasize())
                        let ret_3 := fun_mulDiv(param_6, param_7)
                        let memPos_3 := mload(64)
                        mstore(memPos_3, ret_3)
                        return(memPos_3, 32)
                    }
                    case 0xe9498c35 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let var := fun_mulDiv_769(calldataload(4))
                        let memPos_4 := mload(64)
                        mstore(memPos_4, var)
                        return(memPos_4, 32)
                    }
                }
                revert(0, 0)
            }
            function abi_decode_uint256t_uint256(dataEnd) -> value0, value1
            {
                if slt(add(dataEnd, not(3)), 64) { revert(0, 0) }
                value0 := calldataload(4)
                value1 := calldataload(36)
            }
            function fun_mulDiv_762(var_x, var_denominator) -> var_result
            {
                var_result := 0
                let usr$mm := mulmod(var_x, 0x0de0b6b3a7640000, not(0))
                let var_low := mul(var_x, 0x0de0b6b3a7640000)
                let _1 := lt(usr$mm, var_low)
                let _2 := sub(usr$mm, var_low)
                let var_high := sub(_2, _1)
                if eq(_2, _1)
                {
                    if iszero(var_denominator)
                    {
                        mstore(0, shl(224, 0x4e487b71))
                        mstore(4, 0x12)
                        revert(0, 0x24)
                    }
                    var_result := div(var_low, var_denominator)
                    leave
                }
                if iszero(gt(var_denominator, var_high))
                {
                    mstore(0, 0x4e487b71)
                    mstore(0x20, xor(0x11, mul(3, iszero(var_denominator))))
                    revert(0x1c, 0x24)
                }
                let var_remainder := mulmod(var_x, 0x0de0b6b3a7640000, var_denominator)
                let expr := and(var_denominator, sub(0, var_denominator))
                let var_denominator_1 := div(var_denominator, expr)
                let expr_1 := xor(mul(0x03, var_denominator_1), 0x02)
                let expr_2 := mul(expr_1, sub(0x02, mul(var_denominator_1, expr_1)))
                let expr_3 := mul(expr_2, sub(0x02, mul(var_denominator_1, expr_2)))
                let expr_4 := mul(expr_3, sub(0x02, mul(var_denominator_1, expr_3)))
                let expr_5 := mul(expr_4, sub(0x02, mul(var_denominator_1, expr_4)))
                let expr_6 := mul(expr_5, sub(0x02, mul(var_denominator_1, expr_5)))
                var_result := mul(or(div(sub(var_low, var_remainder), expr), mul(sub(var_high, gt(var_remainder, var_low)), add(div(sub(0, expr), expr), 1))), mul(expr_6, sub(0x02, mul(var_denominator_1, expr_6))))
            }
            function fun_mulDiv_764(var_y, var_denominator) -> var_result
            {
                var_result := 0
                let usr$mm := mulmod(shl(96, 1), var_y, not(0))
                let var_low := shl(96, var_y)
                let _1 := lt(usr$mm, var_low)
                let _2 := sub(usr$mm, var_low)
                let var_high := sub(_2, _1)
                if eq(_2, _1)
                {
                    if iszero(var_denominator)
                    {
                        mstore(0, shl(224, 0x4e487b71))
                        mstore(4, 0x12)
                        revert(0, 0x24)
                    }
                    var_result := div(var_low, var_denominator)
                    leave
                }
                if iszero(gt(var_denominator, var_high))
                {
                    mstore(0, 0x4e487b71)
                    mstore(0x20, xor(0x11, mul(3, iszero(var_denominator))))
                    revert(0x1c, 0x24)
                }
                let var_remainder := mulmod(shl(96, 1), var_y, var_denominator)
                let expr := and(var_denominator, sub(0, var_denominator))
                let var_denominator_1 := div(var_denominator, expr)
                let expr_1 := xor(mul(0x03, var_denominator_1), 0x02)
                let expr_2 := mul(expr_1, sub(0x02, mul(var_denominator_1, expr_1)))
                let expr_3 := mul(expr_2, sub(0x02, mul(var_denominator_1, expr_2)))
                let expr_4 := mul(expr_3, sub(0x02, mul(var_denominator_1, expr_3)))
                let expr_5 := mul(expr_4, sub(0x02, mul(var_denominator_1, expr_4)))
                let expr_6 := mul(expr_5, sub(0x02, mul(var_denominator_1, expr_5)))
                var_result := mul(or(div(sub(var_low, var_remainder), expr), mul(sub(var_high, gt(var_remainder, var_low)), add(div(sub(0, expr), expr), 1))), mul(expr_6, sub(0x02, mul(var_denominator_1, expr_6))))
            }
            function fun_mulDiv_766(var_x, var_y) -> var_result
            {
                let var_result_1 := 0
                var_result := 0
                let usr$mm := mulmod(var_x, var_y, not(0))
                let var_low := mul(var_x, var_y)
                let _1 := lt(usr$mm, var_low)
                let _2 := sub(usr$mm, var_low)
                if eq(_2, _1)
                {
                    var_result_1 := 0
                    var_result := div(var_low, 3)
                    leave
                }
                if iszero(gt(3, sub(_2, _1)))
                {
                    mstore(var_result_1, 0x4e487b71)
                    mstore(0x20, 0x11)
                    revert(0x1c, 0x24)
                }
                var_result := mul(sub(var_low, mulmod(var_x, var_y, 3)), 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab)
            }
            function fun_mulDiv(var_x, var_y) -> var_result
            {
                let var_result_1 := 0
                var_result := 0
                let usr$mm := mulmod(var_x, var_y, not(0))
                let var_low := mul(var_x, var_y)
                let _1 := lt(usr$mm, var_low)
                let _2 := sub(usr$mm, var_low)
                let var_high := sub(_2, _1)
                if eq(_2, _1)
                {
                    var_result_1 := 0
                    var_result := shr(96, var_low)
                    leave
                }
                if iszero(gt(shl(96, 1), var_high))
                {
                    mstore(var_result_1, 0x4e487b71)
                    mstore(0x20, 0x11)
                    revert(0x1c, 0x24)
                }
                let var_remainder := mulmod(var_x, var_y, shl(96, 1))
                var_result := or(shr(96, sub(var_low, var_remainder)), shl(160, sub(var_high, gt(var_remainder, var_low))))
            }
            function fun_mulDiv_769(var_y) -> var_result
            {
                let var_result_1 := 0
                var_result := 0
                let usr$mm := mulmod(0x26f2, var_y, not(0))
                let var_low := mul(0x26f2, var_y)
                let _1 := lt(usr$mm, var_low)
                let _2 := sub(usr$mm, var_low)
                let var_high := sub(_2, _1)
                if eq(_2, _1)
                {
                    var_result_1 := 0
                    var_result := div(var_low, 0x2710)
                    leave
                }
                if iszero(gt(0x2710, var_high))
                {
                    mstore(var_result_1, 0x4e487b71)
                    mstore(0x20, 0x11)
                    revert(0x1c, 0x24)
                }
                let var_remainder := mulmod(0x26f2, var_y, 0x2710)
                var_result := mul(or(shr(4, sub(var_low, var_remainder)), shl(252, sub(var_high, gt(var_remainder, var_low)))), 0xbc01a36e2eb1c432ca57a786c226809d495182a9930be0ded288ce703afb7e91)
            }
        }
        data ".metadata" hex"a264697066735822122078d1f109673e9675c79609bb2ac8c48056d3068a94f3659467059ee13eecda4364736f6c63430008270033"
    }
}
