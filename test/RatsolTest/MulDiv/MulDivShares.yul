/// @use-src 3:"MulDivShares.sol"
object "MulDivShares_3524" {
    code {
        {
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := datasize("MulDivShares_3524_deployed")
            codecopy(_1, dataoffset("MulDivShares_3524_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 0:"@openzeppelin/contracts/utils/Panic.sol", 1:"@openzeppelin/contracts/utils/math/Math.sol", 2:"@openzeppelin/contracts/utils/math/SafeCast.sol", 3:"MulDivShares.sol"
    object "MulDivShares_3524_deployed" {
        code {
            {
                let _1 := memoryguard(128)
                mstore(64, _1)
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x03314efa {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        mstore(_1, sload(1))
                        return(_1, 32)
                    }
                    case 0x71a97305 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _2 := sload(0)
                        let memPos := mload(64)
                        mstore(memPos, _2)
                        return(memPos, 32)
                    }
                    case 0xa035b1fe {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _3 := sload(0)
                        let var := checked_div_uint256(_3, sload(0x01))
                        let memPos_1 := mload(64)
                        mstore(memPos_1, var)
                        return(memPos_1, 32)
                    }
                    case 0xb6b55f25 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value := calldataload(4)
                        let _4 := sload(1)
                        let sum := add(_4, 1)
                        if gt(_4, sum)
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 0x24)
                        }
                        let _5 := sload(0)
                        let sum_1 := add(_5, 1)
                        if gt(_5, sum_1)
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 0x24)
                        }
                        let expr := fun_mulDiv(value, sum, sum_1)
                        sstore(0, checked_add_uint256(_5, value))
                        sstore(1, checked_add_uint256(_4, expr))
                        let memPos_2 := mload(64)
                        mstore(memPos_2, expr)
                        return(memPos_2, 32)
                    }
                }
                revert(0, 0)
            }
            function checked_div_uint256(x, y) -> r
            {
                if iszero(y)
                {
                    mstore(0, shl(224, 0x4e487b71))
                    mstore(4, 0x12)
                    revert(0, 0x24)
                }
                r := div(x, y)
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
                    var_result := checked_div_uint256(var_low, var_denominator)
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
        data ".metadata" hex"a2646970667358221220385908f6da510e5c72158d4e451bb04a3d1523a5ad6faa2842a2fd1e5dab09e164736f6c63430008270033"
    }
}
