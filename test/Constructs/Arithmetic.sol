// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

// Operators, on numbers without a sign.

contract Unchecked {
    uint256 private total;

    function run(uint256 x) external {
        unchecked {
            total += x;
        }
    }
}

contract Division {
    uint256 private total;

    function run(uint256 a, uint256 b) external {
        total = a / b;
    }
}

contract Remainder {
    uint256 private total;

    function run(uint256 a, uint256 b) external {
        total = a % b;
    }
}

contract Square {
    uint256 private total;

    function run(uint8 a) external {
        total = uint256(a) ** 2;
    }
}

contract PowerOfTwo {
    uint256 private total;

    function run(uint8 n) external {
        total = 2 ** n;
    }
}

contract Shifts {
    uint256 private total;

    function run(uint256 x) external {
        total = (x >> 8) & 0xff;
    }
}

contract Truncation {
    uint256 private total;

    function run(uint256 x) external {
        total = uint8(x);
    }
}

contract MulMod {
    uint256 private total;

    function run(uint256 a, uint256 b) external {
        total = mulmod(a, b, 7);
    }
}
