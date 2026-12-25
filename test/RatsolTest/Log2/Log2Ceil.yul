/// @use-src 3:"Log2Ceil.sol"
object "Log2Ceil_3495" {
    code {
        {
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := datasize("Log2Ceil_3495_deployed")
            codecopy(_1, dataoffset("Log2Ceil_3495_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 1:"@openzeppelin/contracts/utils/math/Math.sol", 2:"@openzeppelin/contracts/utils/math/SafeCast.sol", 3:"Log2Ceil.sol"
    object "Log2Ceil_3495_deployed" {
        code {
            {
                let _1 := memoryguard(128)
                mstore(64, _1)
                if gt(calldatasize(), 3)
                {
                    if eq(0xf82c50f1, shr(224, calldataload(0)))
                    {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value := calldataload(4)
                        let result := shl(0x07, gt(value, 0xffffffffffffffffffffffffffffffff))
                        let expr := or(result, shl(0x06, gt(shr(result, value), 0xffffffffffffffff)))
                        let expr_1 := or(expr, shl(0x05, gt(shr(expr, value), 0xffffffff)))
                        let expr_2 := or(expr_1, shl(4, gt(shr(expr_1, value), 0xffff)))
                        let expr_3 := or(expr_2, shl(3, gt(shr(expr_2, value), 0xff)))
                        let expr_4 := or(expr_3, shl(0x02, gt(shr(expr_3, value), 0x0f)))
                        let var_r := or(expr_4, byte(shr(expr_4, value), shl(128, 0x0101020202020303030303030303)))
                        mstore(_1, add(var_r, lt(shl(var_r, 1), value)))
                        return(_1, 32)
                    }
                }
                revert(0, 0)
            }
        }
        data ".metadata" hex"a2646970667358221220b743ff0374678237a155a717d53f12aa488cf9eb87d4f036ce15a1979e06140d64736f6c63430008270033"
    }
}
