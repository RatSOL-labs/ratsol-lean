// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

// Loops, branches, modifiers and internal calls.

contract ForLoop {
    uint256 private total;

    function run(uint8 n) external {
        uint256 t;
        for (uint256 i = 0; i < n; i++) t += 2;
        total = t;
    }
}

// Every call that does not revert runs the loop at least 200 times.
contract LongLoop {
    uint256 private total;

    function run(uint8 n) external {
        require(n >= 200);
        uint256 t;
        for (uint256 i = 0; i < n; i++) t += 2;
        total = t;
    }
}

contract ConstantLoop {
    uint256 private total;

    function run(uint8 x) external {
        uint256 t;
        for (uint256 i = 0; i < 3; i++) t += x;
        total = t;
    }
}

contract WhileLoop {
    uint256 private total;

    function run(uint8 n) external {
        uint256 i;
        while (true) {
            if (i == n) break;
            i++;
        }
        total = i;
    }
}

contract DoWhileLoop {
    uint256 private total;

    function run(uint8 n) external {
        uint256 i;
        do {
            i++;
        } while (i < n);
        total = i;
    }
}

contract Recursion {
    uint256 private total;

    function run(uint8 n) external {
        total = _twice(n);
    }

    function _twice(uint256 n) private pure returns (uint256) {
        if (n == 0) return 0;
        return _twice(n - 1) + 2;
    }
}

// Every call that does not revert goes at least 200 calls deep.
contract DeepRecursion {
    uint256 private total;

    function run(uint8 n) external {
        require(n >= 200);
        total = _twice(n);
    }

    function _twice(uint256 n) private pure returns (uint256) {
        if (n == 0) return 0;
        return _twice(n - 1) + 2;
    }
}

contract Ternary {
    uint256 private total;

    function run(uint256 a, uint256 b) external {
        total = a > b ? a : b;
    }
}

contract ShortCircuit {
    address private owner;
    uint256 private total;

    function run(uint256 x) external {
        require(msg.sender == owner || (x > 10 && x < 20));
        total = x;
    }
}

contract EarlyReturn {
    uint256 private total;

    function run(uint256 x) external {
        if (x == 0) return;
        total = x;
    }
}

contract OnlyOwnerModifier {
    address private owner;
    uint256 private total;

    function run(uint256 x) external onlyOwner {
        total = x;
    }

    modifier onlyOwner() {
        require(msg.sender == owner);
        _;
    }
}

// A reentrancy guard: the modifier has code after the function's body too.
contract LockModifier {
    uint256 private locked;
    uint256 private total;

    function run(uint256 x) external lock {
        total = x;
    }

    modifier lock() {
        require(locked == 0);
        locked = 1;
        _;
        locked = 0;
    }
}

contract Overloaded {
    uint256 private total;

    function run(uint256 x) external {
        total = x;
    }

    function run(uint256 x, uint256 y) external {
        total = x > y ? x : y;
    }
}

contract FunctionPointer {
    uint256 private total;

    function run(uint8 x, bool twice) external {
        function(uint256) pure returns (uint256) f = twice ? _double : _same;
        total = f(x);
    }

    function _double(uint256 x) private pure returns (uint256) {
        return x * 2;
    }

    function _same(uint256 x) private pure returns (uint256) {
        return x;
    }
}
