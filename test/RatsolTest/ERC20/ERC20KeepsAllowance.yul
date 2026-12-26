/// @use-src 0:"src/mutants/ERC20KeepsAllowance.sol"
object "ERC20KeepsAllowance_187" {
    code {
        {
            /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
            let _1 := memoryguard(128)
            if callvalue() { revert(0, 0) }
            let programSize := datasize("ERC20KeepsAllowance_187")
            let argSize := sub(codesize(), programSize)
            let newFreePtr := add(_1, and(add(argSize, 31), not(31)))
            if or(gt(newFreePtr, sub(shl(64, 1), 1)), lt(newFreePtr, _1))
            {
                mstore(/** @src -1:-1:-1 */ 0, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ shl(224, 0x4e487b71))
                mstore(4, 0x41)
                revert(/** @src -1:-1:-1 */ 0, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ 0x24)
            }
            mstore(64, newFreePtr)
            codecopy(_1, programSize, argSize)
            if slt(sub(add(_1, argSize), _1), 32)
            {
                revert(/** @src -1:-1:-1 */ 0, 0)
            }
            /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
            let value := mload(_1)
            sstore(/** @src 0:580:600  "totalSupply = supply" */ 0x02, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ value)
            mstore(/** @src -1:-1:-1 */ 0, /** @src 0:620:630  "msg.sender" */ caller())
            /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
            mstore(32, /** @src -1:-1:-1 */ 0)
            /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
            sstore(keccak256(/** @src -1:-1:-1 */ 0, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ 64), value)
            /// @src 0:655:695  "Transfer(address(0), msg.sender, supply)"
            let _2 := /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ mload(64)
            mstore(_2, value)
            /// @src 0:655:695  "Transfer(address(0), msg.sender, supply)"
            log3(_2, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ 32, /** @src 0:655:695  "Transfer(address(0), msg.sender, supply)" */ 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, /** @src -1:-1:-1 */ 0, /** @src 0:620:630  "msg.sender" */ caller())
            /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
            let _3 := mload(64)
            let _4 := datasize("ERC20KeepsAllowance_187_deployed")
            codecopy(_3, dataoffset("ERC20KeepsAllowance_187_deployed"), _4)
            return(_3, _4)
        }
    }
    /// @use-src 0:"src/mutants/ERC20KeepsAllowance.sol"
    object "ERC20KeepsAllowance_187_deployed" {
        code {
            {
                /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
                mstore(64, memoryguard(128))
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x095ea7b3 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value0 := abi_decode_address()
                        let value := calldataload(36)
                        mstore(0, /** @src 0:801:811  "msg.sender" */ caller())
                        /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
                        mstore(32, 1)
                        let dataSlot := keccak256(0, 64)
                        /// @src 0:791:821  "allowance[msg.sender][spender]"
                        let dataSlot_1 := /** @src -1:-1:-1 */ 0
                        /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
                        mstore(/** @src -1:-1:-1 */ 0, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ and(/** @src 0:791:821  "allowance[msg.sender][spender]" */ value0, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ sub(shl(160, 1), 1)))
                        mstore(0x20, /** @src 0:791:812  "allowance[msg.sender]" */ dataSlot)
                        /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
                        dataSlot_1 := keccak256(/** @src -1:-1:-1 */ 0, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ 0x40)
                        sstore(/** @src 0:791:821  "allowance[msg.sender][spender]" */ dataSlot_1, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ value)
                        /// @src 0:844:880  "Approval(msg.sender, spender, value)"
                        let _1 := /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ mload(64)
                        mstore(_1, value)
                        /// @src 0:844:880  "Approval(msg.sender, spender, value)"
                        log3(_1, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ 32, /** @src 0:844:880  "Approval(msg.sender, spender, value)" */ 0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925, /** @src 0:801:811  "msg.sender" */ caller(), /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ and(/** @src 0:844:880  "Approval(msg.sender, spender, value)" */ value0, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ sub(shl(160, 1), 1)))
                        let memPos := mload(64)
                        mstore(memPos, 1)
                        return(memPos, 32)
                    }
                    case 0x18160ddd {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _2 := sload(/** @src 0:348:374  "uint256 public totalSupply" */ 2)
                        /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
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
                        mstore(0, and(value0_1, sub(shl(160, 1), 1)))
                        mstore(32, 1)
                        let dataSlot_2 := keccak256(0, 64)
                        /// @src 0:1174:1201  "allowance[from][msg.sender]"
                        let dataSlot_3 := /** @src -1:-1:-1 */ 0
                        /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
                        mstore(/** @src -1:-1:-1 */ 0, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ and(/** @src 0:1190:1200  "msg.sender" */ caller(), /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ sub(shl(160, 1), 1)))
                        mstore(0x20, /** @src 0:1174:1201  "allowance[from][msg.sender]" */ dataSlot_2)
                        /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
                        dataSlot_3 := keccak256(/** @src -1:-1:-1 */ 0, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ 0x40)
                        let _3 := sload(/** @src 0:1174:1201  "allowance[from][msg.sender]" */ dataSlot_3)
                        /// @src 0:1211:1321  "if (allowed != type(uint256).max) {..."
                        if /** @src 0:1215:1243  "allowed != type(uint256).max" */ iszero(eq(_3, /** @src 0:1226:1243  "type(uint256).max" */ not(0)))
                        /// @src 0:1211:1321  "if (allowed != type(uint256).max) {..."
                        {
                            /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
                            if /** @src 0:1267:1283  "allowed >= value" */ lt(_3, value_1)
                            /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
                            {
                                let memPtr := mload(64)
                                mstore(memPtr, shl(229, 4594637))
                                mstore(add(memPtr, 4), 32)
                                mstore(add(memPtr, 36), 22)
                                mstore(add(memPtr, 68), "insufficient allowance")
                                revert(memPtr, 100)
                            }
                        }
                        /// @src 0:1350:1355  "value"
                        fun_transfer(value0_1, value1, value_1)
                        /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
                        let memPos_2 := mload(64)
                        mstore(memPos_2, 1)
                        return(memPos_2, 32)
                    }
                    case 0x70a08231 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        mstore(0, and(abi_decode_address(), sub(shl(160, 1), 1)))
                        mstore(32, 0)
                        let _4 := sload(keccak256(0, 64))
                        let memPos_3 := mload(64)
                        mstore(memPos_3, _4)
                        return(memPos_3, 32)
                    }
                    case 0xa9059cbb {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value0_2 := abi_decode_address()
                        /// @src 0:1019:1024  "value"
                        fun_transfer(/** @src 0:1003:1013  "msg.sender" */ caller(), /** @src 0:1019:1024  "value" */ value0_2, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ calldataload(36))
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
                        mstore(32, /** @src 0:278:342  "mapping(address => mapping(address => uint256)) public allowance" */ 1)
                        /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
                        let dataSlot_4 := keccak256(0, 64)
                        /// @src 0:278:342  "mapping(address => mapping(address => uint256)) public allowance"
                        let dataSlot_5 := /** @src -1:-1:-1 */ 0
                        /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
                        mstore(/** @src -1:-1:-1 */ 0, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ and(/** @src 0:278:342  "mapping(address => mapping(address => uint256)) public allowance" */ value1_1, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ sub(shl(160, 1), 1)))
                        mstore(0x20, /** @src 0:278:342  "mapping(address => mapping(address => uint256)) public allowance" */ dataSlot_4)
                        /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
                        dataSlot_5 := keccak256(/** @src -1:-1:-1 */ 0, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ 0x40)
                        let _5 := sload(/** @src 0:278:342  "mapping(address => mapping(address => uint256)) public allowance" */ dataSlot_5)
                        /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
                        let memPos_5 := mload(64)
                        mstore(memPos_5, _5)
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
            /// @ast-id 186 @src 0:1390:1639  "function _transfer(address from, address to, uint256 value) internal {..."
            function fun_transfer(var_from, var_to, var_value)
            {
                /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
                let _1 := and(var_from, sub(shl(160, 1), 1))
                mstore(/** @src 0:1477:1486  "balanceOf" */ 0x00, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ _1)
                mstore(0x20, /** @src 0:1477:1486  "balanceOf" */ 0x00)
                /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
                if /** @src 0:1477:1501  "balanceOf[from] >= value" */ lt(/** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ sload(keccak256(/** @src 0:1477:1486  "balanceOf" */ 0x00, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ 0x40)), /** @src 0:1477:1501  "balanceOf[from] >= value" */ var_value)
                /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
                {
                    let memPtr := mload(0x40)
                    mstore(memPtr, shl(229, 4594637))
                    mstore(add(memPtr, 4), 0x20)
                    mstore(add(memPtr, 36), 20)
                    mstore(add(memPtr, 68), "insufficient balance")
                    revert(memPtr, 100)
                }
                mstore(/** @src 0:1477:1486  "balanceOf" */ 0x00, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ _1)
                mstore(0x20, /** @src 0:1477:1486  "balanceOf" */ 0x00)
                /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
                let dataSlot := keccak256(/** @src 0:1477:1486  "balanceOf" */ 0x00, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ 0x40)
                let _2 := sload(/** @src 0:1536:1560  "balanceOf[from] -= value" */ dataSlot)
                /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
                let diff := sub(_2, var_value)
                if gt(diff, _2)
                {
                    mstore(/** @src 0:1477:1486  "balanceOf" */ 0x00, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ shl(224, 0x4e487b71))
                    mstore(4, 0x11)
                    revert(/** @src 0:1477:1486  "balanceOf" */ 0x00, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ 0x24)
                }
                sstore(dataSlot, diff)
                let _3 := and(var_to, sub(shl(160, 1), 1))
                mstore(/** @src 0:1477:1486  "balanceOf" */ 0x00, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ _3)
                mstore(0x20, /** @src 0:1477:1486  "balanceOf" */ 0x00)
                /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
                let dataSlot_1 := keccak256(/** @src 0:1477:1486  "balanceOf" */ 0x00, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ 0x40)
                let _4 := sload(/** @src 0:1570:1592  "balanceOf[to] += value" */ dataSlot_1)
                /// @src 0:193:1641  "contract ERC20KeepsAllowance {..."
                let sum := add(_4, var_value)
                if gt(_4, sum)
                {
                    mstore(/** @src 0:1477:1486  "balanceOf" */ 0x00, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ shl(224, 0x4e487b71))
                    mstore(4, 0x11)
                    revert(/** @src 0:1477:1486  "balanceOf" */ 0x00, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ 0x24)
                }
                sstore(dataSlot_1, sum)
                /// @src 0:1607:1632  "Transfer(from, to, value)"
                let _5 := /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ mload(0x40)
                mstore(_5, var_value)
                /// @src 0:1607:1632  "Transfer(from, to, value)"
                log3(_5, /** @src 0:193:1641  "contract ERC20KeepsAllowance {..." */ 0x20, /** @src 0:1607:1632  "Transfer(from, to, value)" */ 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, _1, _3)
            }
        }
        data ".metadata" hex"a2646970667358221220c9dfd2e1b858433115869edd89086b73eb3dcaffbe4db1602b799b68a87b3c7764736f6c63430008270033"
    }
}
