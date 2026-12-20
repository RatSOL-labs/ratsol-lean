/// @use-src 0:"src/Receiver.sol"
object "Receiver_24" {
    code {
        {
            /// @src 0:154:370  "contract Receiver {..."
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := datasize("Receiver_24_deployed")
            codecopy(_1, dataoffset("Receiver_24_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 0:"src/Receiver.sol"
    object "Receiver_24_deployed" {
        code {
            {
                /// @src 0:154:370  "contract Receiver {..."
                let _1 := memoryguard(128)
                mstore(64, _1)
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x6dbdf9db {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        mstore(_1, sload(/** @src 0:207:235  "uint256 public fallbackCalls" */ 1))
                        /// @src 0:154:370  "contract Receiver {..."
                        return(_1, 32)
                    }
                    case 0x83a6deb5 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _2 := sload(0)
                        let memPos := mload(64)
                        mstore(memPos, _2)
                        return(memPos, 32)
                    }
                }
                if iszero(calldatasize())
                {
                    let _3 := sload(/** @src 0:279:300  "received += msg.value" */ 0x00)
                    let sum := 0x00
                    /// @src 0:154:370  "contract Receiver {..."
                    sum := add(_3, /** @src 0:291:300  "msg.value" */ callvalue())
                    /// @src 0:154:370  "contract Receiver {..."
                    if gt(_3, sum)
                    {
                        mstore(/** @src 0:279:300  "received += msg.value" */ 0x00, /** @src 0:154:370  "contract Receiver {..." */ shl(224, 0x4e487b71))
                        mstore(4, 0x11)
                        revert(/** @src 0:279:300  "received += msg.value" */ 0x00, /** @src 0:154:370  "contract Receiver {..." */ 0x24)
                    }
                    sstore(/** @src 0:279:300  "received += msg.value" */ 0x00, /** @src 0:154:370  "contract Receiver {..." */ sum)
                    stop()
                }
                if callvalue() { revert(0, 0) }
                let _4 := sload(/** @src 0:360:361  "1" */ 0x01)
                /// @src 0:154:370  "contract Receiver {..."
                let sum_1 := add(_4, /** @src 0:360:361  "1" */ 0x01)
                /// @src 0:154:370  "contract Receiver {..."
                if gt(_4, sum_1)
                {
                    mstore(/** @src -1:-1:-1 */ 0, /** @src 0:154:370  "contract Receiver {..." */ shl(224, 0x4e487b71))
                    mstore(4, 0x11)
                    revert(/** @src -1:-1:-1 */ 0, /** @src 0:154:370  "contract Receiver {..." */ 0x24)
                }
                sstore(/** @src 0:360:361  "1" */ 0x01, /** @src 0:154:370  "contract Receiver {..." */ sum_1)
                stop()
            }
        }
        data ".metadata" hex"a2646970667358221220d31fa1fa4aea0cfbfae84028c6b5057f56365e077904b5e328716e03c9f855e364736f6c63430008270033"
    }
}
