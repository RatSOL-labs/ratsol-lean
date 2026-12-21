/// @use-src 0:"src/Token.sol"
object "Token_61" {
    code {
        {
            /// @src 0:296:759  "contract Token {..."
            let _1 := memoryguard(128)
            if callvalue() { revert(0, 0) }
            let programSize := datasize("Token_61")
            let argSize := sub(codesize(), programSize)
            let newFreePtr := add(_1, and(add(argSize, 31), not(31)))
            if or(gt(newFreePtr, sub(shl(64, 1), 1)), lt(newFreePtr, _1))
            {
                mstore(/** @src -1:-1:-1 */ 0, /** @src 0:296:759  "contract Token {..." */ shl(224, 0x4e487b71))
                mstore(4, 0x41)
                revert(/** @src -1:-1:-1 */ 0, /** @src 0:296:759  "contract Token {..." */ 0x24)
            }
            mstore(64, newFreePtr)
            codecopy(_1, programSize, argSize)
            if slt(sub(add(_1, argSize), _1), 32)
            {
                revert(/** @src -1:-1:-1 */ 0, 0)
            }
            /// @src 0:296:759  "contract Token {..."
            let value := mload(_1)
            sstore(1, value)
            mstore(/** @src -1:-1:-1 */ 0, /** @src 0:478:488  "msg.sender" */ caller())
            /// @src 0:296:759  "contract Token {..."
            mstore(32, /** @src -1:-1:-1 */ 0)
            /// @src 0:296:759  "contract Token {..."
            sstore(keccak256(/** @src -1:-1:-1 */ 0, /** @src 0:296:759  "contract Token {..." */ 64), value)
            let _2 := mload(64)
            let _3 := datasize("Token_61_deployed")
            codecopy(_2, dataoffset("Token_61_deployed"), _3)
            return(_2, _3)
        }
    }
    /// @use-src 0:"src/Token.sol"
    object "Token_61_deployed" {
        code {
            {
                /// @src 0:296:759  "contract Token {..."
                let _1 := memoryguard(128)
                mstore(64, _1)
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x18160ddd {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        mstore(_1, sload(/** @src 0:367:393  "uint256 public totalSupply" */ 1))
                        /// @src 0:296:759  "contract Token {..."
                        return(_1, 32)
                    }
                    case 0x70a08231 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        mstore(0, and(abi_decode_address(), sub(shl(160, 1), 1)))
                        mstore(32, 0)
                        let _2 := sload(keccak256(0, 64))
                        let memPos := mload(64)
                        mstore(memPos, _2)
                        return(memPos, 32)
                    }
                    case 0xa9059cbb {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value0 := abi_decode_address()
                        let value := calldataload(36)
                        mstore(0, /** @src 0:609:619  "msg.sender" */ caller())
                        /// @src 0:296:759  "contract Token {..."
                        mstore(32, 0)
                        if /** @src 0:599:630  "balanceOf[msg.sender] >= amount" */ lt(/** @src 0:296:759  "contract Token {..." */ sload(keccak256(0, 64)), /** @src 0:599:630  "balanceOf[msg.sender] >= amount" */ value)
                        /// @src 0:296:759  "contract Token {..."
                        {
                            let memPtr := mload(64)
                            mstore(memPtr, shl(229, 4594637))
                            mstore(add(memPtr, 4), 32)
                            mstore(add(memPtr, 36), 20)
                            mstore(add(memPtr, 68), "insufficient balance")
                            revert(memPtr, 100)
                        }
                        mstore(0, /** @src 0:609:619  "msg.sender" */ caller())
                        /// @src 0:296:759  "contract Token {..."
                        mstore(32, 0)
                        let dataSlot := keccak256(0, 64)
                        let _3 := sload(/** @src 0:665:696  "balanceOf[msg.sender] -= amount" */ dataSlot)
                        /// @src 0:296:759  "contract Token {..."
                        let diff := sub(_3, value)
                        if gt(diff, _3)
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 36)
                        }
                        sstore(dataSlot, diff)
                        mstore(0, and(value0, sub(shl(160, 1), 1)))
                        mstore(32, 0)
                        let dataSlot_1 := keccak256(0, 64)
                        let _4 := sload(/** @src 0:706:729  "balanceOf[to] += amount" */ dataSlot_1)
                        /// @src 0:296:759  "contract Token {..."
                        let sum := add(_4, value)
                        if gt(_4, sum)
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 36)
                        }
                        sstore(dataSlot_1, sum)
                        let memPos_1 := mload(64)
                        mstore(memPos_1, 1)
                        return(memPos_1, 32)
                    }
                }
                revert(0, 0)
            }
            function abi_decode_address() -> value
            {
                value := calldataload(4)
                if iszero(eq(value, and(value, sub(shl(160, 1), 1)))) { revert(0, 0) }
            }
        }
        data ".metadata" hex"a2646970667358221220e88e4cc40a56afc632e5d09ae721606b5f45813af2aad2c6e5e3e3bd7bd0419e64736f6c63430008270033"
    }
}
