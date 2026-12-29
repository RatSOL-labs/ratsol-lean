/// @use-src 0:"src/mutants/ERC20SilentTransferFrom.sol"
object "ERC20SilentTransferFrom_199" {
    code {
        {
            /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
            let _1 := memoryguard(128)
            if callvalue() { revert(0, 0) }
            let programSize := datasize("ERC20SilentTransferFrom_199")
            let argSize := sub(codesize(), programSize)
            let newFreePtr := add(_1, and(add(argSize, 31), not(31)))
            if or(gt(newFreePtr, sub(shl(64, 1), 1)), lt(newFreePtr, _1))
            {
                mstore(/** @src -1:-1:-1 */ 0, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ shl(224, 0x4e487b71))
                mstore(4, 0x41)
                revert(/** @src -1:-1:-1 */ 0, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ 0x24)
            }
            mstore(64, newFreePtr)
            codecopy(_1, programSize, argSize)
            if slt(sub(add(_1, argSize), _1), 32)
            {
                revert(/** @src -1:-1:-1 */ 0, 0)
            }
            /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
            let value := mload(_1)
            sstore(/** @src 0:597:617  "totalSupply = supply" */ 0x02, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ value)
            mstore(/** @src -1:-1:-1 */ 0, /** @src 0:637:647  "msg.sender" */ caller())
            /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
            mstore(32, /** @src -1:-1:-1 */ 0)
            /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
            sstore(keccak256(/** @src -1:-1:-1 */ 0, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ 64), value)
            /// @src 0:672:712  "Transfer(address(0), msg.sender, supply)"
            let _2 := /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ mload(64)
            mstore(_2, value)
            /// @src 0:672:712  "Transfer(address(0), msg.sender, supply)"
            log3(_2, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ 32, /** @src 0:672:712  "Transfer(address(0), msg.sender, supply)" */ 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, /** @src -1:-1:-1 */ 0, /** @src 0:637:647  "msg.sender" */ caller())
            /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
            let _3 := mload(64)
            let _4 := datasize("ERC20SilentTransferFrom_199_deployed")
            codecopy(_3, dataoffset("ERC20SilentTransferFrom_199_deployed"), _4)
            return(_3, _4)
        }
    }
    /// @use-src 0:"src/mutants/ERC20SilentTransferFrom.sol"
    object "ERC20SilentTransferFrom_199_deployed" {
        code {
            {
                /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                mstore(64, memoryguard(128))
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x095ea7b3 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value0 := abi_decode_address()
                        let value := calldataload(36)
                        mstore(0, /** @src 0:818:828  "msg.sender" */ caller())
                        /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                        mstore(32, 1)
                        let dataSlot := keccak256(0, 64)
                        /// @src 0:808:838  "allowance[msg.sender][spender]"
                        let dataSlot_1 := /** @src -1:-1:-1 */ 0
                        /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                        mstore(/** @src -1:-1:-1 */ 0, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ and(/** @src 0:808:838  "allowance[msg.sender][spender]" */ value0, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ sub(shl(160, 1), 1)))
                        mstore(0x20, /** @src 0:808:829  "allowance[msg.sender]" */ dataSlot)
                        /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                        dataSlot_1 := keccak256(/** @src -1:-1:-1 */ 0, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ 0x40)
                        sstore(/** @src 0:808:838  "allowance[msg.sender][spender]" */ dataSlot_1, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ value)
                        /// @src 0:861:897  "Approval(msg.sender, spender, value)"
                        let _1 := /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ mload(64)
                        mstore(_1, value)
                        /// @src 0:861:897  "Approval(msg.sender, spender, value)"
                        log3(_1, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ 32, /** @src 0:861:897  "Approval(msg.sender, spender, value)" */ 0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925, /** @src 0:818:828  "msg.sender" */ caller(), /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ and(/** @src 0:861:897  "Approval(msg.sender, spender, value)" */ value0, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ sub(shl(160, 1), 1)))
                        let memPos := mload(64)
                        mstore(memPos, 1)
                        return(memPos, 32)
                    }
                    case 0x18160ddd {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _2 := sload(/** @src 0:365:391  "uint256 public totalSupply" */ 2)
                        /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                        let memPos_1 := mload(64)
                        mstore(memPos_1, _2)
                        return(memPos_1, 32)
                    }
                    case 0x23b872dd {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 96) { revert(0, 0) }
                        let value0_1 := abi_decode_address()
                        let value1 := abi_decode_t_address()
                        let value_1 := calldataload(68)
                        let _3 := and(value0_1, sub(shl(160, 1), 1))
                        mstore(0, _3)
                        mstore(32, 1)
                        let dataSlot_2 := keccak256(0, 64)
                        /// @src 0:1237:1264  "allowance[from][msg.sender]"
                        let dataSlot_3 := /** @src -1:-1:-1 */ 0
                        /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                        mstore(/** @src -1:-1:-1 */ 0, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ and(/** @src 0:1253:1263  "msg.sender" */ caller(), /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ sub(shl(160, 1), 1)))
                        mstore(0x20, /** @src 0:1237:1264  "allowance[from][msg.sender]" */ dataSlot_2)
                        /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                        dataSlot_3 := keccak256(/** @src -1:-1:-1 */ 0, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ 0x40)
                        let _4 := sload(/** @src 0:1237:1264  "allowance[from][msg.sender]" */ dataSlot_3)
                        /// @src 0:1274:1443  "if (allowed != type(uint256).max) {..."
                        if /** @src 0:1278:1306  "allowed != type(uint256).max" */ iszero(eq(_4, /** @src 0:1289:1306  "type(uint256).max" */ not(0)))
                        /// @src 0:1274:1443  "if (allowed != type(uint256).max) {..."
                        {
                            /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                            if /** @src 0:1330:1346  "allowed >= value" */ lt(_4, value_1)
                            /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                            {
                                let memPtr := mload(64)
                                mstore(memPtr, shl(229, 4594637))
                                mstore(add(memPtr, 4), 32)
                                mstore(add(memPtr, 36), 22)
                                mstore(add(memPtr, 68), "insufficient allowance")
                                revert(memPtr, 100)
                            }
                            /// @src 0:1417:1432  "allowed - value"
                            let expr := checked_sub_uint256(_4, value_1)
                            /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                            mstore(0, _3)
                            mstore(32, 1)
                            let dataSlot_4 := keccak256(0, 64)
                            /// @src 0:1387:1414  "allowance[from][msg.sender]"
                            let dataSlot_5 := /** @src -1:-1:-1 */ 0
                            /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                            mstore(/** @src -1:-1:-1 */ 0, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ and(/** @src 0:1253:1263  "msg.sender" */ caller(), /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ sub(shl(160, 1), 1)))
                            mstore(0x20, /** @src 0:1387:1402  "allowance[from]" */ dataSlot_4)
                            /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                            dataSlot_5 := keccak256(/** @src -1:-1:-1 */ 0, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ 0x40)
                            sstore(/** @src 0:1387:1414  "allowance[from][msg.sender]" */ dataSlot_5, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ expr)
                        }
                        /// @src 0:1472:1477  "value"
                        fun_transfer(value0_1, value1, value_1)
                        /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                        let memPos_2 := mload(64)
                        mstore(memPos_2, 1)
                        return(memPos_2, 32)
                    }
                    case 0x70a08231 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        mstore(0, and(abi_decode_address(), sub(shl(160, 1), 1)))
                        mstore(32, 0)
                        let _5 := sload(keccak256(0, 64))
                        let memPos_3 := mload(64)
                        mstore(memPos_3, _5)
                        return(memPos_3, 32)
                    }
                    case 0xa9059cbb {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value0_2 := abi_decode_address()
                        let value_2 := calldataload(36)
                        /// @src 0:1036:1041  "value"
                        fun_transfer(/** @src 0:1020:1030  "msg.sender" */ caller(), /** @src 0:1036:1041  "value" */ value0_2, value_2)
                        /// @src 0:1057:1088  "Transfer(msg.sender, to, value)"
                        let _6 := /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ mload(64)
                        mstore(_6, value_2)
                        /// @src 0:1057:1088  "Transfer(msg.sender, to, value)"
                        log3(_6, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ 32, /** @src 0:1057:1088  "Transfer(msg.sender, to, value)" */ 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, /** @src 0:1020:1030  "msg.sender" */ caller(), /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ and(/** @src 0:1057:1088  "Transfer(msg.sender, to, value)" */ value0_2, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ sub(shl(160, 1), 1)))
                        let memPos_4 := mload(64)
                        mstore(memPos_4, 1)
                        return(memPos_4, 32)
                    }
                    case 0xdd62ed3e {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value0_3 := abi_decode_address()
                        let value1_1 := abi_decode_t_address()
                        mstore(0, and(value0_3, sub(shl(160, 1), 1)))
                        mstore(32, /** @src 0:295:359  "mapping(address => mapping(address => uint256)) public allowance" */ 1)
                        /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                        let dataSlot_6 := keccak256(0, 64)
                        /// @src 0:295:359  "mapping(address => mapping(address => uint256)) public allowance"
                        let dataSlot_7 := /** @src -1:-1:-1 */ 0
                        /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                        mstore(/** @src -1:-1:-1 */ 0, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ and(/** @src 0:295:359  "mapping(address => mapping(address => uint256)) public allowance" */ value1_1, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ sub(shl(160, 1), 1)))
                        mstore(0x20, /** @src 0:295:359  "mapping(address => mapping(address => uint256)) public allowance" */ dataSlot_6)
                        /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                        dataSlot_7 := keccak256(/** @src -1:-1:-1 */ 0, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ 0x40)
                        let _7 := sload(/** @src 0:295:359  "mapping(address => mapping(address => uint256)) public allowance" */ dataSlot_7)
                        /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                        let memPos_5 := mload(64)
                        mstore(memPos_5, _7)
                        return(memPos_5, 32)
                    }
                }
                revert(0, 0)
            }
            function abi_decode_address() -> value
            {
                value := calldataload(4)
                if iszero(eq(value, and(value, sub(shl(160, 1), 1)))) { revert(0, 0) }
            }
            function abi_decode_t_address() -> value
            {
                value := calldataload(36)
                if iszero(eq(value, and(value, sub(shl(160, 1), 1)))) { revert(0, 0) }
            }
            function checked_sub_uint256(x, y) -> diff
            {
                diff := sub(x, y)
                if gt(diff, x)
                {
                    mstore(0, shl(224, 0x4e487b71))
                    mstore(4, 0x11)
                    revert(0, 0x24)
                }
            }
            /// @ast-id 198 @src 0:1512:1721  "function _transfer(address from, address to, uint256 value) internal {..."
            function fun_transfer(var_from, var_to, var_value)
            {
                /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                let _1 := and(var_from, sub(shl(160, 1), 1))
                mstore(/** @src 0:1599:1608  "balanceOf" */ 0x00, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ _1)
                mstore(0x20, /** @src 0:1599:1608  "balanceOf" */ 0x00)
                /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                if /** @src 0:1599:1623  "balanceOf[from] >= value" */ lt(/** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ sload(keccak256(/** @src 0:1599:1608  "balanceOf" */ 0x00, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ 0x40)), /** @src 0:1599:1623  "balanceOf[from] >= value" */ var_value)
                /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                {
                    let memPtr := mload(0x40)
                    mstore(memPtr, shl(229, 4594637))
                    mstore(add(memPtr, 4), 0x20)
                    mstore(add(memPtr, 36), 20)
                    mstore(add(memPtr, 68), "insufficient balance")
                    revert(memPtr, 100)
                }
                mstore(/** @src 0:1599:1608  "balanceOf" */ 0x00, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ _1)
                mstore(0x20, /** @src 0:1599:1608  "balanceOf" */ 0x00)
                /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                let dataSlot := keccak256(/** @src 0:1599:1608  "balanceOf" */ 0x00, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ 0x40)
                sstore(dataSlot, /** @src 0:1658:1682  "balanceOf[from] -= value" */ checked_sub_uint256(/** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ sload(/** @src 0:1658:1682  "balanceOf[from] -= value" */ dataSlot), var_value))
                /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                mstore(/** @src 0:1599:1608  "balanceOf" */ 0x00, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ and(var_to, sub(shl(160, 1), 1)))
                mstore(0x20, /** @src 0:1599:1608  "balanceOf" */ 0x00)
                /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                let dataSlot_1 := keccak256(/** @src 0:1599:1608  "balanceOf" */ 0x00, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ 0x40)
                let _2 := sload(/** @src 0:1692:1714  "balanceOf[to] += value" */ dataSlot_1)
                /// @src 0:206:1723  "contract ERC20SilentTransferFrom {..."
                let sum := add(_2, var_value)
                if gt(_2, sum)
                {
                    mstore(/** @src 0:1599:1608  "balanceOf" */ 0x00, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ shl(224, 0x4e487b71))
                    mstore(4, 0x11)
                    revert(/** @src 0:1599:1608  "balanceOf" */ 0x00, /** @src 0:206:1723  "contract ERC20SilentTransferFrom {..." */ 0x24)
                }
                sstore(dataSlot_1, sum)
            }
        }
        data ".metadata" hex"a2646970667358221220b3459e7bfdb2fe85ad521466865f57c85047c17b96bca782feebb23e35c7c2b164736f6c63430008270033"
    }
}
