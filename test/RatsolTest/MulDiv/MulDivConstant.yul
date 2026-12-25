/// @use-src 3:"MulDivConstant.sol"
object "MulDivConstant_3496" {
    code {
        {
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := datasize("MulDivConstant_3496_deployed")
            codecopy(_1, dataoffset("MulDivConstant_3496_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 0:"@openzeppelin/contracts/utils/Panic.sol", 1:"@openzeppelin/contracts/utils/math/Math.sol", 2:"@openzeppelin/contracts/utils/math/SafeCast.sol", 3:"MulDivConstant.sol"
    object "MulDivConstant_3496_deployed" {
        code {
            {
                mstore(64, memoryguard(128))
                if gt(calldatasize(), 3)
                {
                    if eq(0x939f5ea4, shr(224, calldataload(0)))
                    {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let ret := fun_mulDiv(calldataload(4), calldataload(36))
                        let memPos := mload(64)
                        mstore(memPos, ret)
                        return(memPos, 32)
                    }
                }
                revert(0, 0)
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
                    var_result := div(var_low, 0x2710)
                    leave
                }
                if iszero(gt(0x2710, var_high))
                {
                    mstore(var_result_1, 0x4e487b71)
                    mstore(0x20, 0x11)
                    revert(0x1c, 0x24)
                }
                let var_remainder := mulmod(var_x, var_y, 0x2710)
                var_result := mul(or(shr(4, sub(var_low, var_remainder)), shl(252, sub(var_high, gt(var_remainder, var_low)))), 0xbc01a36e2eb1c432ca57a786c226809d495182a9930be0ded288ce703afb7e91)
            }
        }
        data ".metadata" hex"a26469706673582212206f4019426502ff58ca5cd4f7535eeea5737cac7f5591f3f7aaaeaca08d9804d064736f6c63430008270033"
    }
}
