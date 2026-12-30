// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

// Inline assembly that a constructor runs. Whoever deploys a contract may send bytes after the creation code
// and the constructor's arguments, and a constructor that reads them can leave any storage it wants.

contract CodeCopyInConstructor {
    uint256 private fee;

    constructor() {
        assembly {
            if gt(codesize(), 20000) {
                codecopy(0, sub(codesize(), 32), 32)
                sstore(fee.slot, mload(0))
            }
        }
    }

    function run(uint8 x) external {
        fee = x;
    }
}

contract CodeSizeInConstructor {
    uint256 private supply;

    constructor() {
        uint256 size;
        assembly {
            size := codesize()
        }
        require(size > 20000);
    }

    function run() external {
        supply = 100;
    }
}

function _codeSize() pure returns (uint256 size) {
    assembly {
        size := codesize()
    }
}

contract WithFee {
    uint256 internal fee;

    constructor(uint256 fee_) {
        fee = fee_;
    }
}

contract CodeSizeForBaseConstructor is WithFee(_codeSize()) {
    function run(uint8 x) external {
        fee = x;
    }
}

// `solc` copies the arguments, and every byte after them, to memory
contract MemoryInConstructor {
    uint256 private fee;

    constructor(uint256) {
        assembly {
            let end := mload(0x40)
            if gt(end, 5000) {
                sstore(fee.slot, mload(sub(end, 32)))
            }
        }
    }

    function run(uint8 x) external {
        fee = x;
    }
}

// Solidity itself reads the memory here
contract MemoryPointerInConstructor {
    uint256 private fee;

    modifier readsMemory() {
        uint256[] memory values;
        assembly {
            values := 5024
        }
        fee = values.length;
        _;
    }

    constructor(uint256) readsMemory {}

    function run(uint8 x) external {
        fee = x;
    }
}

contract AssemblyInConstructor {
    uint256 private fee;

    constructor() {
        assembly {
            sstore(fee.slot, 100)
        }
    }

    function run(uint8 x) external {
        fee = x;
    }
}

contract AssemblyNextToConstructor {
    uint256 private fee;

    constructor(uint8 fee_) {
        fee = fee_;
    }

    function run(uint8 x) external {
        assembly {
            sstore(fee.slot, x)
        }
    }
}

// `return` in the assembly of a constructor deploys the bytes it returns. Here they are CALLER SELFDESTRUCT, in
// place of the runtime code `solc` writes, which a result is about.
contract ReturnInConstructor {
    address private owner;

    constructor() {
        owner = msg.sender;
        assembly {
            mstore(0, shl(240, 0x33ff))
            return(0, 2)
        }
    }

    function run(address newOwner) external {
        require(msg.sender == owner);
        owner = newOwner;
    }
}

// only for whoever deploys it with `true`
contract ReturnInConstructorIf {
    address private owner;

    constructor(bool other) {
        owner = msg.sender;
        if (other) {
            assembly {
                mstore(0, shl(240, 0x33ff))
                return(0, 2)
            }
        }
    }

    function run(address newOwner) external {
        require(msg.sender == owner);
        owner = newOwner;
    }
}

// an account without code
contract StopInModifierOfConstructor {
    uint256 private fee;

    modifier stops() {
        _;
        if (msg.sender != address(0)) {
            assembly {
                stop()
            }
        }
    }

    constructor() stops {}

    function run(uint8 x) external {
        fee = x;
    }
}

function _deployOther(bool other) returns (uint256) {
    if (other) {
        assembly {
            mstore(0, shl(240, 0x33ff))
            return(0, 2)
        }
    }
    return 1;
}

contract ReturnForBaseConstructor is WithFee(_deployOther(msg.sender != address(0))) {
    function run(uint8 x) external {
        fee = x;
    }
}

contract EndsInBase {
    constructor() {
        _end();
    }

    function _end() internal virtual {}
}

contract ReturnInOverride is EndsInBase {
    uint256 private fee;

    function _end() internal override {
        _deployOther(msg.sender != address(0));
    }

    function run(uint8 x) external {
        fee = x;
    }
}

// right for a call, but not in a constructor
contract ReturnInSharedFunction {
    uint256 private fee;

    constructor() {
        if (msg.sender != address(0)) run(7);
    }

    function run(uint8 x) public {
        assembly {
            sstore(fee.slot, x)
            stop()
        }
    }
}

// a constructor with assembly that does not end the deployment, next to a function with `return`
contract ReturnInFunctionOnly {
    uint256 private fee;

    constructor() {
        assembly {
            sstore(fee.slot, 7)
        }
    }

    function run(uint8 x) external returns (uint256) {
        assembly {
            sstore(fee.slot, x)
            mstore(0, x)
            return(0, 32)
        }
    }
}

// on the EVM, the deployment always fails
contract ReturnDataCopyInConstructor {
    uint256 private fee;

    constructor() {
        assembly {
            returndatacopy(0, 0, 1)
        }
    }

    function run(uint8 x) external {
        fee = x;
    }
}
