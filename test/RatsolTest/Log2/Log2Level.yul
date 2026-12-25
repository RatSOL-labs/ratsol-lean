/// @use-src 3:"Log2Level.sol"
object "Log2Level_3517" {
    code {
        {
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := datasize("Log2Level_3517_deployed")
            codecopy(_1, dataoffset("Log2Level_3517_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 1:"@openzeppelin/contracts/utils/math/Math.sol", 2:"@openzeppelin/contracts/utils/math/SafeCast.sol", 3:"Log2Level.sol"
    object "Log2Level_3517_deployed" {
        code {
            {
                let _1 := memoryguard(128)
                mstore(64, _1)
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x6d5e3032 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        mstore(_1, fun_log2(calldataload(4)))
                        return(_1, 32)
                    }
                    case 0x6fd5ae15 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _2 := sload(1)
                        let memPos := mload(64)
                        mstore(memPos, _2)
                        return(memPos, 32)
                    }
                    case 0x949d225d {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _3 := sload(0)
                        let memPos_1 := mload(64)
                        mstore(memPos_1, _3)
                        return(memPos_1, 32)
                    }
                    case 0xb6b55f25 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let _4 := sload(0)
                        let sum := add(_4, calldataload(4))
                        if gt(_4, sum)
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 0x24)
                        }
                        sstore(0, sum)
                        let expr := fun_log2(sum)
                        sstore(1, expr)
                        let memPos_2 := mload(64)
                        mstore(memPos_2, expr)
                        return(memPos_2, 32)
                    }
                }
                revert(0, 0)
            }
            function fun_log2(var_x) -> var_r
            {
                let result := shl(0x07, gt(var_x, 0xffffffffffffffffffffffffffffffff))
                let expr := or(result, shl(0x06, gt(shr(result, var_x), 0xffffffffffffffff)))
                let expr_1 := or(expr, shl(0x05, gt(shr(expr, var_x), 0xffffffff)))
                let expr_2 := or(expr_1, shl(0x04, gt(shr(expr_1, var_x), 0xffff)))
                let expr_3 := or(expr_2, shl(0x03, gt(shr(expr_2, var_x), 0xff)))
                let expr_4 := or(expr_3, shl(0x02, gt(shr(expr_3, var_x), 0x0f)))
                var_r := or(expr_4, byte(shr(expr_4, var_x), shl(128, 0x0101020202020303030303030303)))
            }
        }
        data ".metadata" hex"a2646970667358221220fde09f2530da1cdd3ef63cf04be12b9e8e4121626b95a39ede02c2d07e6f6a9a64736f6c63430008270033"
    }
}
