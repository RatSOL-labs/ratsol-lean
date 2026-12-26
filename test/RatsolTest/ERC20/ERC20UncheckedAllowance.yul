/// @use-src 0:"src/mutants/ERC20UncheckedAllowance.sol"
object "ERC20UncheckedAllowance_192" {
    code {
        {
            /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
            let _1 := memoryguard(128)
            if callvalue() { revert(0, 0) }
            let programSize := datasize("ERC20UncheckedAllowance_192")
            let argSize := sub(codesize(), programSize)
            let newFreePtr := add(_1, and(add(argSize, 31), not(31)))
            if or(gt(newFreePtr, sub(shl(64, 1), 1)), lt(newFreePtr, _1))
            {
                mstore(/** @src -1:-1:-1 */ 0, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ shl(224, 0x4e487b71))
                mstore(4, 0x41)
                revert(/** @src -1:-1:-1 */ 0, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ 0x24)
            }
            mstore(64, newFreePtr)
            codecopy(_1, programSize, argSize)
            if slt(sub(add(_1, argSize), _1), 32)
            {
                revert(/** @src -1:-1:-1 */ 0, 0)
            }
            /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
            let value := mload(_1)
            sstore(/** @src 0:597:617  "totalSupply = supply" */ 0x02, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ value)
            mstore(/** @src -1:-1:-1 */ 0, /** @src 0:637:647  "msg.sender" */ caller())
            /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
            mstore(32, /** @src -1:-1:-1 */ 0)
            /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
            sstore(keccak256(/** @src -1:-1:-1 */ 0, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ 64), value)
            /// @src 0:672:712  "Transfer(address(0), msg.sender, supply)"
            let _2 := /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ mload(64)
            mstore(_2, value)
            /// @src 0:672:712  "Transfer(address(0), msg.sender, supply)"
            log3(_2, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ 32, /** @src 0:672:712  "Transfer(address(0), msg.sender, supply)" */ 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, /** @src -1:-1:-1 */ 0, /** @src 0:637:647  "msg.sender" */ caller())
            /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
            let _3 := mload(64)
            let _4 := datasize("ERC20UncheckedAllowance_192_deployed")
            codecopy(_3, dataoffset("ERC20UncheckedAllowance_192_deployed"), _4)
            return(_3, _4)
        }
    }
    /// @use-src 0:"src/mutants/ERC20UncheckedAllowance.sol"
    object "ERC20UncheckedAllowance_192_deployed" {
        code {
            {
                /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                mstore(64, memoryguard(128))
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x095ea7b3 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value0 := abi_decode_t_address()
                        let value := calldataload(36)
                        mstore(0, /** @src 0:818:828  "msg.sender" */ caller())
                        /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                        mstore(32, 1)
                        let dataSlot := keccak256(0, 64)
                        /// @src 0:808:838  "allowance[msg.sender][spender]"
                        let dataSlot_1 := /** @src -1:-1:-1 */ 0
                        /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                        mstore(/** @src -1:-1:-1 */ 0, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ and(/** @src 0:808:838  "allowance[msg.sender][spender]" */ value0, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ sub(shl(160, 1), 1)))
                        mstore(0x20, /** @src 0:808:829  "allowance[msg.sender]" */ dataSlot)
                        /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                        dataSlot_1 := keccak256(/** @src -1:-1:-1 */ 0, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ 0x40)
                        sstore(/** @src 0:808:838  "allowance[msg.sender][spender]" */ dataSlot_1, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ value)
                        /// @src 0:861:897  "Approval(msg.sender, spender, value)"
                        let _1 := /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ mload(64)
                        mstore(_1, value)
                        /// @src 0:861:897  "Approval(msg.sender, spender, value)"
                        log3(_1, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ 32, /** @src 0:861:897  "Approval(msg.sender, spender, value)" */ 0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925, /** @src 0:818:828  "msg.sender" */ caller(), /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ and(/** @src 0:861:897  "Approval(msg.sender, spender, value)" */ value0, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ sub(shl(160, 1), 1)))
                        let memPos := mload(64)
                        mstore(memPos, 1)
                        return(memPos, 32)
                    }
                    case 0x18160ddd {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _2 := sload(/** @src 0:365:391  "uint256 public totalSupply" */ 2)
                        /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                        let memPos_1 := mload(64)
                        mstore(memPos_1, _2)
                        return(memPos_1, 32)
                    }
                    case 0x23b872dd {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 96) { revert(0, 0) }
                        let value0_1 := abi_decode_t_address()
                        let value1 := abi_decode_address()
                        let value_1 := calldataload(68)
                        let _3 := and(value0_1, sub(shl(160, 1), 1))
                        mstore(0, _3)
                        mstore(32, 1)
                        let dataSlot_2 := keccak256(0, 64)
                        /// @src 0:1191:1218  "allowance[from][msg.sender]"
                        let dataSlot_3 := /** @src -1:-1:-1 */ 0
                        /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                        mstore(/** @src -1:-1:-1 */ 0, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ and(/** @src 0:1207:1217  "msg.sender" */ caller(), /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ sub(shl(160, 1), 1)))
                        mstore(0x20, /** @src 0:1191:1218  "allowance[from][msg.sender]" */ dataSlot_2)
                        /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                        dataSlot_3 := keccak256(/** @src -1:-1:-1 */ 0, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ 0x40)
                        let _4 := sload(/** @src 0:1191:1218  "allowance[from][msg.sender]" */ dataSlot_3)
                        /// @src 0:1228:1374  "if (allowed != type(uint256).max) {..."
                        if /** @src 0:1232:1260  "allowed != type(uint256).max" */ iszero(eq(_4, /** @src 0:1243:1260  "type(uint256).max" */ not(0)))
                        /// @src 0:1228:1374  "if (allowed != type(uint256).max) {..."
                        {
                            /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                            mstore(0, _3)
                            mstore(32, 1)
                            let dataSlot_4 := keccak256(0, 64)
                            /// @src 0:1304:1331  "allowance[from][msg.sender]"
                            let dataSlot_5 := /** @src -1:-1:-1 */ 0
                            /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                            mstore(/** @src -1:-1:-1 */ 0, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ and(/** @src 0:1207:1217  "msg.sender" */ caller(), /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ sub(shl(160, 1), 1)))
                            mstore(0x20, /** @src 0:1304:1319  "allowance[from]" */ dataSlot_4)
                            /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                            dataSlot_5 := keccak256(/** @src -1:-1:-1 */ 0, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ 0x40)
                            sstore(/** @src 0:1304:1331  "allowance[from][msg.sender]" */ dataSlot_5, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ sub(/** @src 0:1334:1349  "allowed - value" */ _4, value_1))
                        }
                        /// @src 0:1403:1408  "value"
                        fun_transfer(value0_1, value1, value_1)
                        /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                        let memPos_2 := mload(64)
                        mstore(memPos_2, 1)
                        return(memPos_2, 32)
                    }
                    case 0x70a08231 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        mstore(0, and(abi_decode_t_address(), sub(shl(160, 1), 1)))
                        mstore(32, 0)
                        let _5 := sload(keccak256(0, 64))
                        let memPos_3 := mload(64)
                        mstore(memPos_3, _5)
                        return(memPos_3, 32)
                    }
                    case 0xa9059cbb {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value0_2 := abi_decode_t_address()
                        /// @src 0:1036:1041  "value"
                        fun_transfer(/** @src 0:1020:1030  "msg.sender" */ caller(), /** @src 0:1036:1041  "value" */ value0_2, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ calldataload(36))
                        let memPos_4 := mload(64)
                        mstore(memPos_4, 1)
                        return(memPos_4, 32)
                    }
                    case 0xdd62ed3e {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value0_3 := abi_decode_t_address()
                        let value1_1 := abi_decode_address()
                        mstore(0, and(value0_3, sub(shl(160, 1), 1)))
                        mstore(32, /** @src 0:295:359  "mapping(address => mapping(address => uint256)) public allowance" */ 1)
                        /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                        let dataSlot_6 := keccak256(0, 64)
                        /// @src 0:295:359  "mapping(address => mapping(address => uint256)) public allowance"
                        let dataSlot_7 := /** @src -1:-1:-1 */ 0
                        /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                        mstore(/** @src -1:-1:-1 */ 0, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ and(/** @src 0:295:359  "mapping(address => mapping(address => uint256)) public allowance" */ value1_1, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ sub(shl(160, 1), 1)))
                        mstore(0x20, /** @src 0:295:359  "mapping(address => mapping(address => uint256)) public allowance" */ dataSlot_6)
                        /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                        dataSlot_7 := keccak256(/** @src -1:-1:-1 */ 0, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ 0x40)
                        let _6 := sload(/** @src 0:295:359  "mapping(address => mapping(address => uint256)) public allowance" */ dataSlot_7)
                        /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                        let memPos_5 := mload(64)
                        mstore(memPos_5, _6)
                        return(memPos_5, 32)
                    }
                }
                revert(0, 0)
            }
            function abi_decode_t_address() -> value
            {
                value := calldataload(4)
                if iszero(eq(value, and(value, sub(shl(160, 1), 1)))) { revert(0, 0) }
            }
            function abi_decode_address() -> value
            {
                value := calldataload(36)
                if iszero(eq(value, and(value, sub(shl(160, 1), 1)))) { revert(0, 0) }
            }
            /// @ast-id 191 @src 0:1443:1692  "function _transfer(address from, address to, uint256 value) internal {..."
            function fun_transfer(var_from, var_to, var_value)
            {
                /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                let _1 := and(var_from, sub(shl(160, 1), 1))
                mstore(/** @src 0:1530:1539  "balanceOf" */ 0x00, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ _1)
                mstore(0x20, /** @src 0:1530:1539  "balanceOf" */ 0x00)
                /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                if /** @src 0:1530:1554  "balanceOf[from] >= value" */ lt(/** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ sload(keccak256(/** @src 0:1530:1539  "balanceOf" */ 0x00, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ 0x40)), /** @src 0:1530:1554  "balanceOf[from] >= value" */ var_value)
                /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                {
                    let memPtr := mload(0x40)
                    mstore(memPtr, shl(229, 4594637))
                    mstore(add(memPtr, 4), 0x20)
                    mstore(add(memPtr, 36), 20)
                    mstore(add(memPtr, 68), "insufficient balance")
                    revert(memPtr, 100)
                }
                mstore(/** @src 0:1530:1539  "balanceOf" */ 0x00, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ _1)
                mstore(0x20, /** @src 0:1530:1539  "balanceOf" */ 0x00)
                /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                let dataSlot := keccak256(/** @src 0:1530:1539  "balanceOf" */ 0x00, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ 0x40)
                let _2 := sload(/** @src 0:1589:1613  "balanceOf[from] -= value" */ dataSlot)
                /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                let diff := sub(_2, var_value)
                if gt(diff, _2)
                {
                    mstore(/** @src 0:1530:1539  "balanceOf" */ 0x00, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ shl(224, 0x4e487b71))
                    mstore(4, 0x11)
                    revert(/** @src 0:1530:1539  "balanceOf" */ 0x00, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ 0x24)
                }
                sstore(dataSlot, diff)
                let _3 := and(var_to, sub(shl(160, 1), 1))
                mstore(/** @src 0:1530:1539  "balanceOf" */ 0x00, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ _3)
                mstore(0x20, /** @src 0:1530:1539  "balanceOf" */ 0x00)
                /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                let dataSlot_1 := keccak256(/** @src 0:1530:1539  "balanceOf" */ 0x00, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ 0x40)
                let _4 := sload(/** @src 0:1623:1645  "balanceOf[to] += value" */ dataSlot_1)
                /// @src 0:206:1694  "contract ERC20UncheckedAllowance {..."
                let sum := add(_4, var_value)
                if gt(_4, sum)
                {
                    mstore(/** @src 0:1530:1539  "balanceOf" */ 0x00, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ shl(224, 0x4e487b71))
                    mstore(4, 0x11)
                    revert(/** @src 0:1530:1539  "balanceOf" */ 0x00, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ 0x24)
                }
                sstore(dataSlot_1, sum)
                /// @src 0:1660:1685  "Transfer(from, to, value)"
                let _5 := /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ mload(0x40)
                mstore(_5, var_value)
                /// @src 0:1660:1685  "Transfer(from, to, value)"
                log3(_5, /** @src 0:206:1694  "contract ERC20UncheckedAllowance {..." */ 0x20, /** @src 0:1660:1685  "Transfer(from, to, value)" */ 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, _1, _3)
            }
        }
        data ".metadata" hex"a2646970667358221220d11c1bfdc9d56725c1bc335976071938511f4cf83c9a5012942f6a0d66d1137e64736f6c63430008270033"
    }
}
