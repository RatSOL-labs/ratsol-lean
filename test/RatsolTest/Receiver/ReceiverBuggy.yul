/// @use-src 0:"src/mutants/ReceiverBuggy.sol"
object "ReceiverBuggy_23" {
    code {
        {
            /// @src 0:158:387  "contract ReceiverBuggy {..."
            let _1 := memoryguard(128)
            mstore(64, _1)
            if callvalue() { revert(0, 0) }
            let _2 := datasize("ReceiverBuggy_23_deployed")
            codecopy(_1, dataoffset("ReceiverBuggy_23_deployed"), _2)
            return(_1, _2)
        }
    }
    /// @use-src 0:"src/mutants/ReceiverBuggy.sol"
    object "ReceiverBuggy_23_deployed" {
        code {
            {
                /// @src 0:158:387  "contract ReceiverBuggy {..."
                let _1 := memoryguard(128)
                mstore(64, _1)
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x6dbdf9db {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        mstore(_1, sload(/** @src 0:216:244  "uint256 public fallbackCalls" */ 1))
                        /// @src 0:158:387  "contract ReceiverBuggy {..."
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
                    let _3 := sload(/** @src 0:288:309  "received += msg.value" */ 0x00)
                    let sum := 0x00
                    /// @src 0:158:387  "contract ReceiverBuggy {..."
                    sum := add(_3, /** @src 0:300:309  "msg.value" */ callvalue())
                    /// @src 0:158:387  "contract ReceiverBuggy {..."
                    if gt(_3, sum)
                    {
                        mstore(/** @src 0:288:309  "received += msg.value" */ 0x00, /** @src 0:158:387  "contract ReceiverBuggy {..." */ shl(224, 0x4e487b71))
                        mstore(4, 0x11)
                        revert(/** @src 0:288:309  "received += msg.value" */ 0x00, /** @src 0:158:387  "contract ReceiverBuggy {..." */ 0x24)
                    }
                    sstore(/** @src 0:288:309  "received += msg.value" */ 0x00, /** @src 0:158:387  "contract ReceiverBuggy {..." */ sum)
                    stop()
                }
                let _4 := sload(/** @src 0:377:378  "1" */ 0x01)
                /// @src 0:158:387  "contract ReceiverBuggy {..."
                let sum_1 := add(_4, /** @src 0:377:378  "1" */ 0x01)
                /// @src 0:158:387  "contract ReceiverBuggy {..."
                if gt(_4, sum_1)
                {
                    mstore(/** @src -1:-1:-1 */ 0, /** @src 0:158:387  "contract ReceiverBuggy {..." */ shl(224, 0x4e487b71))
                    mstore(4, 0x11)
                    revert(/** @src -1:-1:-1 */ 0, /** @src 0:158:387  "contract ReceiverBuggy {..." */ 0x24)
                }
                sstore(/** @src 0:377:378  "1" */ 0x01, /** @src 0:158:387  "contract ReceiverBuggy {..." */ sum_1)
                stop()
            }
        }
        data ".metadata" hex"a2646970667358221220fe61f9dd32461512ea77b1728659d7455400634c3365cec7113e1b9ad2d1604164736f6c63430008270033"
    }
}
