// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

// What a contract has besides ordinary functions.

contract Base {
    uint256 internal total;
}

contract Inheritance is Base {
    function run(uint256 x) external {
        total = x;
    }
}

interface IRun {
    function run(uint256 x) external;
}

contract ImplementsInterface is IRun {
    uint256 private total;

    function run(uint256 x) external {
        total = x;
    }
}

contract Receive {
    uint256 private total;

    function run(uint256 x) external {
        total = x;
    }

    receive() external payable {
        total = 0;
    }
}

contract Fallback {
    uint256 private total;

    function run(uint256 x) external {
        total = x;
    }

    fallback() external {
        total = 0;
    }
}

contract InitialValue {
    uint256 private total = 500;

    function run(uint8 x) external {
        total = x;
    }
}

contract PayableConstructor {
    uint256 private total;

    function run(uint8 x) external {
        total = x;
    }

    constructor() payable {
        total = msg.value;
    }
}

contract LoopInConstructor {
    uint256 private total;

    function run(uint8 x) external {
        total = x;
    }

    constructor() {
        for (uint256 i = 0; i < 3; i++) total += 100 * i;
    }
}

contract StorageBaseSlot layout at 100 {
    uint256 private total;

    function run(uint256 x) external {
        total = x;
    }
}
