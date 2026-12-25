/// @use-src 3:"Log2Floor.sol"
object "Log2Floor_3492" {
    code {
        {
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := datasize("Log2Floor_3492_deployed")
            codecopy(_1, dataoffset("Log2Floor_3492_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 1:"@openzeppelin/contracts/utils/math/Math.sol", 2:"@openzeppelin/contracts/utils/math/SafeCast.sol", 3:"Log2Floor.sol"
    object "Log2Floor_3492_deployed" {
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
                        mstore(_1, or(expr_4, byte(shr(expr_4, value), shl(128, 0x0101020202020303030303030303))))
                        return(_1, 32)
                    }
                }
                revert(0, 0)
            }
        }
        data ".metadata" hex"a2646970667358221220d4d1c3175c15035dc259a2c0c64423f2aba4c15725463775755def8662e5faef64736f6c63430008270033"
    }
}
