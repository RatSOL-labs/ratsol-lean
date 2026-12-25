/// @use-src 3:"MulDivOnce.sol"
object "MulDivOnce_3498" {
    code {
        {
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := datasize("MulDivOnce_3498_deployed")
            codecopy(_1, dataoffset("MulDivOnce_3498_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 0:"@openzeppelin/contracts/utils/Panic.sol", 1:"@openzeppelin/contracts/utils/math/Math.sol", 2:"@openzeppelin/contracts/utils/math/SafeCast.sol", 3:"MulDivOnce.sol"
    object "MulDivOnce_3498_deployed" {
        code {
            {
                mstore(64, memoryguard(128))
                if gt(calldatasize(), 3)
                {
                    if eq(0xad615dec, shr(224, calldataload(0)))
                    {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 96) { revert(0, 0) }
                        let ret := fun_mulDiv(calldataload(4), calldataload(36), calldataload(68))
                        let memPos := mload(64)
                        mstore(memPos, ret)
                        return(memPos, 32)
                    }
                }
                revert(0, 0)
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
        }
        data ".metadata" hex"a2646970667358221220a48774635f266297080181a17158a1bf78b2e416377286e00da159ed4acb2a4664736f6c63430008270033"
    }
}
