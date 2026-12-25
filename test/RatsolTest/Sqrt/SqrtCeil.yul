/// @use-src 3:"SqrtCeil.sol"
object "SqrtCeil_3495" {
    code {
        {
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := datasize("SqrtCeil_3495_deployed")
            codecopy(_1, dataoffset("SqrtCeil_3495_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 1:"@openzeppelin/contracts/utils/math/Math.sol", 2:"@openzeppelin/contracts/utils/math/SafeCast.sol", 3:"SqrtCeil.sol"
    object "SqrtCeil_3495_deployed" {
        code {
            {
                mstore(64, memoryguard(128))
                if gt(calldatasize(), 3)
                {
                    if eq(0xe56bf027, shr(224, calldataload(0)))
                    {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value := calldataload(4)
                        let expr := fun_sqrt(value)
                        let memPos := mload(64)
                        mstore(memPos, add(expr, lt(mul(expr, expr), value)))
                        return(memPos, 32)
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
        data ".metadata" hex"a2646970667358221220edc5e8789fafaad2c74641d935fde1b4ab3e4d8a86fae376ee8a1a340f96dcf164736f6c63430008270033"
    }
}
