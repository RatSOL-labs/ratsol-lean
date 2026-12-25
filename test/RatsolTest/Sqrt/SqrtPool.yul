/// @use-src 3:"SqrtPool.sol"
object "SqrtPool_3524" {
    code {
        {
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := datasize("SqrtPool_3524_deployed")
            codecopy(_1, dataoffset("SqrtPool_3524_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 1:"@openzeppelin/contracts/utils/math/Math.sol", 2:"@openzeppelin/contracts/utils/math/SafeCast.sol", 3:"SqrtPool.sol"
    object "SqrtPool_3524_deployed" {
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
                        mstore(_1, sload(0))
                        return(_1, 32)
                    }
                    case 0x4082de67 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value := calldataload(4)
                        let value_1 := calldataload(36)
                        if iszero(iszero(sload(0))) { revert(0, 0) }
                        let product := mul(value, value_1)
                        if iszero(or(iszero(value), eq(value_1, div(product, value))))
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 36)
                        }
                        let expr := fun_sqrt(product)
                        sstore(0, expr)
                        let memPos := mload(64)
                        mstore(memPos, expr)
                        return(memPos, 32)
                    }
                    case 0xc3d9c4b4 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let var := checked_div_uint256(calldataload(4), sload(0))
                        let memPos_1 := mload(64)
                        mstore(memPos_1, var)
                        return(memPos_1, 32)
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
                let result_1 := shr(0x01, add(result, checked_div_uint256(var_a, result)))
                let result_2 := shr(0x01, add(result_1, checked_div_uint256(var_a, result_1)))
                let result_3 := shr(0x01, add(result_2, checked_div_uint256(var_a, result_2)))
                let result_4 := shr(0x01, add(result_3, checked_div_uint256(var_a, result_3)))
                let result_5 := shr(0x01, add(result_4, checked_div_uint256(var_a, result_4)))
                let result_6 := shr(0x01, add(result_5, checked_div_uint256(var_a, result_5)))
                var := sub(result_6, gt(result_6, checked_div_uint256(var_a, result_6)))
            }
        }
        data ".metadata" hex"a26469706673582212205bd369cfa389a61a2e87646030d47c91defb84dd4b76fff961a39c19aaec2ddc64736f6c63430008270033"
    }
}
