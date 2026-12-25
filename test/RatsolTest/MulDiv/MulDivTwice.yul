/// @use-src 3:"MulDivTwice.sol"
object "MulDivTwice_3511" {
    code {
        {
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := datasize("MulDivTwice_3511_deployed")
            codecopy(_1, dataoffset("MulDivTwice_3511_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 0:"@openzeppelin/contracts/utils/Panic.sol", 1:"@openzeppelin/contracts/utils/math/Math.sol", 2:"@openzeppelin/contracts/utils/math/SafeCast.sol", 3:"MulDivTwice.sol"
    object "MulDivTwice_3511_deployed" {
        code {
            {
                mstore(64, memoryguard(128))
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0xad615dec {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 96) { revert(0, 0) }
                        let ret := fun_mulDiv(calldataload(4), calldataload(36), calldataload(68))
                        let memPos := mload(64)
                        mstore(memPos, ret)
                        return(memPos, 32)
                    }
                    case 0xe56bf027 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let var := fun_sqrt(calldataload(4))
                        let memPos_1 := mload(64)
                        mstore(memPos_1, var)
                        return(memPos_1, 32)
                    }
                }
                revert(0, 0)
            }
            function wrapping_div_uint256(x, y) -> r
            {
                if iszero(y)
                {
                    mstore(0, shl(224, 0x4e487b71))
                    mstore(4, 0x12)
                    revert(0, 0x24)
                }
                r := div(x, y)
            }
            function fun_mulDiv(var_x, var_y, var_denominator) -> var_result
            {
                var_result := 0
                let usr$mm := mulmod(var_x, var_y, not(0))
                let var_low := mul(var_x, var_y)
                let _1 := lt(usr$mm, var_low)
                let _2 := sub(usr$mm, var_low)
                let var_high := sub(_2, _1)
                if eq(_2, _1)
                {
                    var_result := wrapping_div_uint256(var_low, var_denominator)
                    leave
                }
                if iszero(gt(var_denominator, var_high))
                {
                    mstore(0, 0x4e487b71)
                    mstore(0x20, xor(0x11, mul(3, iszero(var_denominator))))
                    revert(0x1c, 0x24)
                }
                let var_remainder := mulmod(var_x, var_y, var_denominator)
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
            function fun_sqrt(var_a) -> var
            {
                var := 0
                if iszero(gt(var_a, 0x01))
                {
                    var := var_a
                    leave
                }
                let var_aa := var_a
                let var_xn := 0x01
                if iszero(lt(var_a, shl(128, 1)))
                {
                    var_aa := shr(0x80, var_a)
                    var_xn := 0x010000000000000000
                }
                if iszero(lt(var_aa, 0x010000000000000000))
                {
                    var_aa := shr(0x40, var_aa)
                    var_xn := shl(0x20, var_xn)
                }
                if iszero(lt(var_aa, 0x0100000000))
                {
                    var_aa := shr(0x20, var_aa)
                    var_xn := shl(0x10, var_xn)
                }
                if iszero(lt(var_aa, 0x010000))
                {
                    var_aa := shr(0x10, var_aa)
                    var_xn := shl(0x08, var_xn)
                }
                if iszero(lt(var_aa, 0x0100))
                {
                    var_aa := shr(0x08, var_aa)
                    var_xn := shl(0x04, var_xn)
                }
                if iszero(lt(var_aa, 0x10))
                {
                    var_aa := shr(0x04, var_aa)
                    var_xn := shl(0x02, var_xn)
                }
                if iszero(lt(var_aa, 0x04)) { var_xn := shl(0x01, var_xn) }
                let result := shr(0x01, mul(0x03, var_xn))
                let result_1 := shr(0x01, add(result, wrapping_div_uint256(var_a, result)))
                let result_2 := shr(0x01, add(result_1, wrapping_div_uint256(var_a, result_1)))
                let result_3 := shr(0x01, add(result_2, wrapping_div_uint256(var_a, result_2)))
                let result_4 := shr(0x01, add(result_3, wrapping_div_uint256(var_a, result_3)))
                let result_5 := shr(0x01, add(result_4, wrapping_div_uint256(var_a, result_4)))
                let result_6 := shr(0x01, add(result_5, wrapping_div_uint256(var_a, result_5)))
                var := sub(result_6, gt(result_6, wrapping_div_uint256(var_a, result_6)))
            }
        }
        data ".metadata" hex"a26469706673582212209459af79ef1b4ce7a76cff8d54abcc26764aef47bd71ef4df5d2dafa7a0417b864736f6c63430008270033"
    }
}
