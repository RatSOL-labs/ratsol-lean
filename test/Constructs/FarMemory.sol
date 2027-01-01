// SPDX-License-Identifier: MIT
pragma solidity 0.8.39;

// memory so far out that no gas pays for it: on the EVM, `run` always fails in the first five contracts

contract FarLoad {
    uint256 private total;

    function run(uint256 x) external {
        assembly {
            sstore(total.slot, add(x, mload(shl(200, 1))))
        }
    }
}

contract FarLog {
    uint256 private total;

    function run(uint256 x) external {
        total = x;
        assembly {
            log0(shl(200, 1), 1)
        }
    }
}

contract FarReturn {
    uint256 private total;

    function run(uint256 x) external {
        total = x;
        assembly {
            return(shl(200, 1), 1)
        }
    }
}

contract FarCopy {
    uint256 private total;

    function run(uint256 x) external {
        total = x;
        assembly {
            mcopy(0, shl(200, 1), 1)
        }
    }
}

contract FarAllocation {
    uint256 private total;

    function run(uint256 x) external {
        bytes memory b = new bytes(2 ** 40);
        total = x + b.length - b.length;
    }
}

// on the EVM, the deployment always fails
contract FarLogInConstructor {
    uint256 private total;

    constructor() {
        assembly {
            log0(shl(200, 1), 1)
        }
    }

    function run(uint256 x) external {
        total = x;
    }
}

// no byte is used, so this costs nothing
contract FarWithoutLength {
    uint256 private total;

    function run(uint256 x) external {
        total = x;
        assembly {
            log0(shl(200, 1), 0)
        }
    }
}
