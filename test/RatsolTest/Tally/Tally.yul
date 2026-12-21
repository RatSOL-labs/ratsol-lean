/// @use-src 0:"src/Tally.sol"
object "Tally_72" {
    code {
        {
            /// @src 0:339:835  "contract Tally {..."
            let _1 := memoryguard(128)
            if callvalue() { revert(0, 0) }
            let programSize := datasize("Tally_72")
            let argSize := sub(codesize(), programSize)
            let newFreePtr := add(_1, and(add(argSize, 31), not(31)))
            if or(gt(newFreePtr, sub(shl(64, 1), 1)), lt(newFreePtr, _1))
            {
                mstore(/** @src -1:-1:-1 */ 0, /** @src 0:339:835  "contract Tally {..." */ shl(224, 0x4e487b71))
                mstore(4, 0x41)
                revert(/** @src -1:-1:-1 */ 0, /** @src 0:339:835  "contract Tally {..." */ 0x24)
            }
            mstore(64, newFreePtr)
            codecopy(_1, programSize, argSize)
            if slt(sub(add(_1, argSize), _1), 32)
            {
                revert(/** @src -1:-1:-1 */ 0, 0)
            }
            /// @src 0:339:835  "contract Tally {..."
            sstore(/** @src 0:494:504  "cap = cap_" */ 0x02, /** @src 0:339:835  "contract Tally {..." */ mload(_1))
            let _2 := mload(64)
            let _3 := datasize("Tally_72_deployed")
            codecopy(_2, dataoffset("Tally_72_deployed"), _3)
            return(_2, _3)
        }
    }
    /// @use-src 0:"src/Tally.sol"
    object "Tally_72_deployed" {
        code {
            {
                /// @src 0:339:835  "contract Tally {..."
                let _1 := memoryguard(128)
                mstore(64, _1)
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x0568e65e {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let value := calldataload(4)
                        let _2 := and(value, sub(shl(160, 1), 1))
                        if iszero(eq(value, _2)) { revert(0, 0) }
                        mstore(0, _2)
                        mstore(32, 0)
                        mstore(_1, sload(keccak256(0, 64)))
                        return(_1, 32)
                    }
                    case 0x1003e2d2 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        /// @src 0:580:592  "_min(x, cap)"
                        let _3 := fun_min(/** @src 0:339:835  "contract Tally {..." */ calldataload(4), sload(/** @src 0:588:591  "cap" */ 0x02))
                        /// @src 0:339:835  "contract Tally {..."
                        mstore(0, /** @src 0:568:578  "msg.sender" */ caller())
                        /// @src 0:339:835  "contract Tally {..."
                        mstore(32, 0)
                        let dataSlot := keccak256(0, 64)
                        sstore(dataSlot, /** @src 0:664:678  "counts[a] += x" */ checked_add_uint256(/** @src 0:339:835  "contract Tally {..." */ sload(/** @src 0:664:678  "counts[a] += x" */ dataSlot), _3))
                        /// @src 0:339:835  "contract Tally {..."
                        sstore(1, /** @src 0:688:698  "total += x" */ checked_add_uint256(/** @src 0:339:835  "contract Tally {..." */ sload(1), /** @src 0:688:698  "total += x" */ _3))
                        /// @src 0:339:835  "contract Tally {..."
                        return(0, 0)
                    }
                    case 0x2ddbd13a {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _4 := sload(/** @src 0:407:427  "uint256 public total" */ 1)
                        /// @src 0:339:835  "contract Tally {..."
                        let memPos := mload(64)
                        mstore(memPos, _4)
                        return(memPos, 32)
                    }
                    case 0x355274ea {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _5 := sload(/** @src 0:433:451  "uint256 public cap" */ 2)
                        /// @src 0:339:835  "contract Tally {..."
                        let memPos_1 := mload(64)
                        mstore(memPos_1, _5)
                        return(memPos_1, 32)
                    }
                }
                revert(0, 0)
            }
            /// @ast-id 71 @src 0:711:833  "function _min(uint256 a, uint256 b) internal pure returns (uint256) {..."
            function fun_min(var_a, var_b) -> var
            {
                /// @src 0:770:777  "uint256"
                var := /** @src 0:339:835  "contract Tally {..." */ 0
                /// @src 0:789:808  "if (a < b) return a"
                if /** @src 0:793:798  "a < b" */ lt(var_a, var_b)
                /// @src 0:789:808  "if (a < b) return a"
                {
                    /// @src 0:800:808  "return a"
                    var := var_a
                    leave
                }
                /// @src 0:818:826  "return b"
                var := var_b
            }
            /// @src 0:339:835  "contract Tally {..."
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
        }
        data ".metadata" hex"a264697066735822122045f7a2490bee98d0ffd60a04aa9872537281519933d6a90dfc84f6c4271d38e864736f6c63430008270033"
    }
}
