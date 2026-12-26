/// @use-src 0:"src/ERC20.sol"
object "ERC20_198" {
    code {
        {
            /// @src 0:394:1887  "contract ERC20 {..."
            let _1 := memoryguard(128)
            if callvalue() { revert(0, 0) }
            let programSize := datasize("ERC20_198")
            let argSize := sub(codesize(), programSize)
            let newFreePtr := add(_1, and(add(argSize, 31), not(31)))
            if or(gt(newFreePtr, sub(shl(64, 1), 1)), lt(newFreePtr, _1))
            {
                mstore(/** @src -1:-1:-1 */ 0, /** @src 0:394:1887  "contract ERC20 {..." */ shl(224, 0x4e487b71))
                mstore(4, 0x41)
                revert(/** @src -1:-1:-1 */ 0, /** @src 0:394:1887  "contract ERC20 {..." */ 0x24)
            }
            mstore(64, newFreePtr)
            codecopy(_1, programSize, argSize)
            if slt(sub(add(_1, argSize), _1), 32)
            {
                revert(/** @src -1:-1:-1 */ 0, 0)
            }
            /// @src 0:394:1887  "contract ERC20 {..."
            let value := mload(_1)
            sstore(/** @src 0:767:787  "totalSupply = supply" */ 0x02, /** @src 0:394:1887  "contract ERC20 {..." */ value)
            mstore(/** @src -1:-1:-1 */ 0, /** @src 0:807:817  "msg.sender" */ caller())
            /// @src 0:394:1887  "contract ERC20 {..."
            mstore(32, /** @src -1:-1:-1 */ 0)
            /// @src 0:394:1887  "contract ERC20 {..."
            sstore(keccak256(/** @src -1:-1:-1 */ 0, /** @src 0:394:1887  "contract ERC20 {..." */ 64), value)
            /// @src 0:842:882  "Transfer(address(0), msg.sender, supply)"
            let _2 := /** @src 0:394:1887  "contract ERC20 {..." */ mload(64)
            mstore(_2, value)
            /// @src 0:842:882  "Transfer(address(0), msg.sender, supply)"
            log3(_2, /** @src 0:394:1887  "contract ERC20 {..." */ 32, /** @src 0:842:882  "Transfer(address(0), msg.sender, supply)" */ 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, /** @src -1:-1:-1 */ 0, /** @src 0:807:817  "msg.sender" */ caller())
            /// @src 0:394:1887  "contract ERC20 {..."
            let _3 := mload(64)
            let _4 := datasize("ERC20_198_deployed")
            codecopy(_3, dataoffset("ERC20_198_deployed"), _4)
            return(_3, _4)
        }
    }
    /// @use-src 0:"src/ERC20.sol"
    object "ERC20_198_deployed" {
        code {
            {
                /// @src 0:394:1887  "contract ERC20 {..."
                mstore(64, memoryguard(128))
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x095ea7b3 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
                        let value0 := abi_decode_t_address()
                        let value := calldataload(36)
                        mstore(0, /** @src 0:988:998  "msg.sender" */ caller())
                        /// @src 0:394:1887  "contract ERC20 {..."
                        mstore(32, 1)
                        let dataSlot := keccak256(0, 64)
                        /// @src 0:978:1008  "allowance[msg.sender][spender]"
                        let dataSlot_1 := /** @src -1:-1:-1 */ 0
                        /// @src 0:394:1887  "contract ERC20 {..."
                        mstore(/** @src -1:-1:-1 */ 0, /** @src 0:394:1887  "contract ERC20 {..." */ and(/** @src 0:978:1008  "allowance[msg.sender][spender]" */ value0, /** @src 0:394:1887  "contract ERC20 {..." */ sub(shl(160, 1), 1)))
                        mstore(0x20, /** @src 0:978:999  "allowance[msg.sender]" */ dataSlot)
                        /// @src 0:394:1887  "contract ERC20 {..."
                        dataSlot_1 := keccak256(/** @src -1:-1:-1 */ 0, /** @src 0:394:1887  "contract ERC20 {..." */ 0x40)
                        sstore(/** @src 0:978:1008  "allowance[msg.sender][spender]" */ dataSlot_1, /** @src 0:394:1887  "contract ERC20 {..." */ value)
                        /// @src 0:1031:1067  "Approval(msg.sender, spender, value)"
                        let _1 := /** @src 0:394:1887  "contract ERC20 {..." */ mload(64)
                        mstore(_1, value)
                        /// @src 0:1031:1067  "Approval(msg.sender, spender, value)"
                        log3(_1, /** @src 0:394:1887  "contract ERC20 {..." */ 32, /** @src 0:1031:1067  "Approval(msg.sender, spender, value)" */ 0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925, /** @src 0:988:998  "msg.sender" */ caller(), /** @src 0:394:1887  "contract ERC20 {..." */ and(/** @src 0:1031:1067  "Approval(msg.sender, spender, value)" */ value0, /** @src 0:394:1887  "contract ERC20 {..." */ sub(shl(160, 1), 1)))
                        let memPos := mload(64)
                        mstore(memPos, 1)
                        return(memPos, 32)
                    }
                    case 0x18160ddd {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _2 := sload(/** @src 0:535:561  "uint256 public totalSupply" */ 2)
                        /// @src 0:394:1887  "contract ERC20 {..."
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
                        /// @src 0:1361:1388  "allowance[from][msg.sender]"
                        let dataSlot_3 := /** @src -1:-1:-1 */ 0
                        /// @src 0:394:1887  "contract ERC20 {..."
                        mstore(/** @src -1:-1:-1 */ 0, /** @src 0:394:1887  "contract ERC20 {..." */ and(/** @src 0:1377:1387  "msg.sender" */ caller(), /** @src 0:394:1887  "contract ERC20 {..." */ sub(shl(160, 1), 1)))
                        mstore(0x20, /** @src 0:1361:1388  "allowance[from][msg.sender]" */ dataSlot_2)
                        /// @src 0:394:1887  "contract ERC20 {..."
                        dataSlot_3 := keccak256(/** @src -1:-1:-1 */ 0, /** @src 0:394:1887  "contract ERC20 {..." */ 0x40)
                        let _4 := sload(/** @src 0:1361:1388  "allowance[from][msg.sender]" */ dataSlot_3)
                        /// @src 0:1398:1567  "if (allowed != type(uint256).max) {..."
                        if /** @src 0:1402:1430  "allowed != type(uint256).max" */ iszero(eq(_4, /** @src 0:1413:1430  "type(uint256).max" */ not(0)))
                        /// @src 0:1398:1567  "if (allowed != type(uint256).max) {..."
                        {
                            /// @src 0:394:1887  "contract ERC20 {..."
                            if /** @src 0:1454:1470  "allowed >= value" */ lt(_4, value_1)
                            /// @src 0:394:1887  "contract ERC20 {..."
                            {
                                let memPtr := mload(64)
                                mstore(memPtr, shl(229, 4594637))
                                mstore(add(memPtr, 4), 32)
                                mstore(add(memPtr, 36), 22)
                                mstore(add(memPtr, 68), "insufficient allowance")
                                revert(memPtr, 100)
                            }
                            /// @src 0:1541:1556  "allowed - value"
                            let expr := checked_sub_uint256(_4, value_1)
                            /// @src 0:394:1887  "contract ERC20 {..."
                            mstore(0, _3)
                            mstore(32, 1)
                            let dataSlot_4 := keccak256(0, 64)
                            /// @src 0:1511:1538  "allowance[from][msg.sender]"
                            let dataSlot_5 := /** @src -1:-1:-1 */ 0
                            /// @src 0:394:1887  "contract ERC20 {..."
                            mstore(/** @src -1:-1:-1 */ 0, /** @src 0:394:1887  "contract ERC20 {..." */ and(/** @src 0:1377:1387  "msg.sender" */ caller(), /** @src 0:394:1887  "contract ERC20 {..." */ sub(shl(160, 1), 1)))
                            mstore(0x20, /** @src 0:1511:1526  "allowance[from]" */ dataSlot_4)
                            /// @src 0:394:1887  "contract ERC20 {..."
                            dataSlot_5 := keccak256(/** @src -1:-1:-1 */ 0, /** @src 0:394:1887  "contract ERC20 {..." */ 0x40)
                            sstore(/** @src 0:1511:1538  "allowance[from][msg.sender]" */ dataSlot_5, /** @src 0:394:1887  "contract ERC20 {..." */ expr)
                        }
                        /// @src 0:1596:1601  "value"
                        fun_transfer(value0_1, value1, value_1)
                        /// @src 0:394:1887  "contract ERC20 {..."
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
                        /// @src 0:1206:1211  "value"
                        fun_transfer(/** @src 0:1190:1200  "msg.sender" */ caller(), /** @src 0:1206:1211  "value" */ value0_2, /** @src 0:394:1887  "contract ERC20 {..." */ calldataload(36))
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
                        mstore(32, /** @src 0:465:529  "mapping(address => mapping(address => uint256)) public allowance" */ 1)
                        /// @src 0:394:1887  "contract ERC20 {..."
                        let dataSlot_6 := keccak256(0, 64)
                        /// @src 0:465:529  "mapping(address => mapping(address => uint256)) public allowance"
                        let dataSlot_7 := /** @src -1:-1:-1 */ 0
                        /// @src 0:394:1887  "contract ERC20 {..."
                        mstore(/** @src -1:-1:-1 */ 0, /** @src 0:394:1887  "contract ERC20 {..." */ and(/** @src 0:465:529  "mapping(address => mapping(address => uint256)) public allowance" */ value1_1, /** @src 0:394:1887  "contract ERC20 {..." */ sub(shl(160, 1), 1)))
                        mstore(0x20, /** @src 0:465:529  "mapping(address => mapping(address => uint256)) public allowance" */ dataSlot_6)
                        /// @src 0:394:1887  "contract ERC20 {..."
                        dataSlot_7 := keccak256(/** @src -1:-1:-1 */ 0, /** @src 0:394:1887  "contract ERC20 {..." */ 0x40)
                        let _6 := sload(/** @src 0:465:529  "mapping(address => mapping(address => uint256)) public allowance" */ dataSlot_7)
                        /// @src 0:394:1887  "contract ERC20 {..."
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
            /// @ast-id 197 @src 0:1636:1885  "function _transfer(address from, address to, uint256 value) internal {..."
            function fun_transfer(var_from, var_to, var_value)
            {
                /// @src 0:394:1887  "contract ERC20 {..."
                let _1 := and(var_from, sub(shl(160, 1), 1))
                mstore(/** @src 0:1723:1732  "balanceOf" */ 0x00, /** @src 0:394:1887  "contract ERC20 {..." */ _1)
                mstore(0x20, /** @src 0:1723:1732  "balanceOf" */ 0x00)
                /// @src 0:394:1887  "contract ERC20 {..."
                if /** @src 0:1723:1747  "balanceOf[from] >= value" */ lt(/** @src 0:394:1887  "contract ERC20 {..." */ sload(keccak256(/** @src 0:1723:1732  "balanceOf" */ 0x00, /** @src 0:394:1887  "contract ERC20 {..." */ 0x40)), /** @src 0:1723:1747  "balanceOf[from] >= value" */ var_value)
                /// @src 0:394:1887  "contract ERC20 {..."
                {
                    let memPtr := mload(0x40)
                    mstore(memPtr, shl(229, 4594637))
                    mstore(add(memPtr, 4), 0x20)
                    mstore(add(memPtr, 36), 20)
                    mstore(add(memPtr, 68), "insufficient balance")
                    revert(memPtr, 100)
                }
                mstore(/** @src 0:1723:1732  "balanceOf" */ 0x00, /** @src 0:394:1887  "contract ERC20 {..." */ _1)
                mstore(0x20, /** @src 0:1723:1732  "balanceOf" */ 0x00)
                /// @src 0:394:1887  "contract ERC20 {..."
                let dataSlot := keccak256(/** @src 0:1723:1732  "balanceOf" */ 0x00, /** @src 0:394:1887  "contract ERC20 {..." */ 0x40)
                sstore(dataSlot, /** @src 0:1782:1806  "balanceOf[from] -= value" */ checked_sub_uint256(/** @src 0:394:1887  "contract ERC20 {..." */ sload(/** @src 0:1782:1806  "balanceOf[from] -= value" */ dataSlot), var_value))
                /// @src 0:394:1887  "contract ERC20 {..."
                let _2 := and(var_to, sub(shl(160, 1), 1))
                mstore(/** @src 0:1723:1732  "balanceOf" */ 0x00, /** @src 0:394:1887  "contract ERC20 {..." */ _2)
                mstore(0x20, /** @src 0:1723:1732  "balanceOf" */ 0x00)
                /// @src 0:394:1887  "contract ERC20 {..."
                let dataSlot_1 := keccak256(/** @src 0:1723:1732  "balanceOf" */ 0x00, /** @src 0:394:1887  "contract ERC20 {..." */ 0x40)
                let _3 := sload(/** @src 0:1816:1838  "balanceOf[to] += value" */ dataSlot_1)
                /// @src 0:394:1887  "contract ERC20 {..."
                let sum := add(_3, var_value)
                if gt(_3, sum)
                {
                    mstore(/** @src 0:1723:1732  "balanceOf" */ 0x00, /** @src 0:394:1887  "contract ERC20 {..." */ shl(224, 0x4e487b71))
                    mstore(4, 0x11)
                    revert(/** @src 0:1723:1732  "balanceOf" */ 0x00, /** @src 0:394:1887  "contract ERC20 {..." */ 0x24)
                }
                sstore(dataSlot_1, sum)
                /// @src 0:1853:1878  "Transfer(from, to, value)"
                let _4 := /** @src 0:394:1887  "contract ERC20 {..." */ mload(0x40)
                mstore(_4, var_value)
                /// @src 0:1853:1878  "Transfer(from, to, value)"
                log3(_4, /** @src 0:394:1887  "contract ERC20 {..." */ 0x20, /** @src 0:1853:1878  "Transfer(from, to, value)" */ 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, _1, _2)
            }
        }
        data ".metadata" hex"a2646970667358221220bb2a85980c7c49438dacb96c4a4a1d1b7206735d482ec730f545854092411ad964736f6c63430008270033"
    }
}
