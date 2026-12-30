// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

// Inline assembly.

contract AssemblyArithmetic {
    uint256 private total;

    function run(uint8 x) external {
        uint256 t;
        assembly {
            t := add(mul(x, 2), 1)
        }
        total = t;
    }
}

contract AssemblyStorage {
    uint256 private total;

    function run(uint256 x) external {
        assembly {
            sstore(total.slot, x)
        }
    }
}

// Writes a slot that no state variable has.
contract AssemblyOtherSlot {
    uint256 private total;

    function run(uint256 x) external {
        total = x;
        assembly {
            sstore(12345, x)
        }
    }
}

contract AssemblyMemory {
    uint256 private total;

    function run(uint256 x) external {
        uint256 t;
        assembly {
            let p := mload(0x40)
            mstore(p, x)
            t := mload(p)
        }
        total = t;
    }
}

contract AssemblyReturn {
    uint256 private total;

    function run(uint256 x) external returns (uint256) {
        total = x;
        assembly {
            mstore(0, x)
            return(0, 32)
        }
    }
}

contract AssemblyStop {
    uint256 private total;

    function run(uint256 x) external {
        total = x;
        assembly {
            stop()
        }
    }
}

contract AssemblyRevert {
    uint256 private total;

    function run(uint256 x) external {
        assembly {
            if iszero(x) { revert(0, 0) }
        }
        total = x;
    }
}

contract AssemblyInvalid {
    uint256 private total;

    function run(uint256 x) external {
        assembly {
            if iszero(x) { invalid() }
        }
        total = x;
    }
}

contract AssemblyLoop {
    uint256 private total;

    function run(uint8 n) external {
        uint256 t;
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) } { t := add(t, 2) }
        }
        total = t;
    }
}

contract AssemblyCalldata {
    uint256 private total;

    function run(uint256 x) external {
        uint256 t;
        assembly {
            t := calldataload(4)
        }
        total = t;
    }
}

// there is no return data to copy, so on the EVM `run` always fails
contract AssemblyReturnDataCopy {
    uint256 private total;

    function run(uint256 x) external {
        total = x;
        assembly {
            returndatacopy(0, 0, 1)
        }
    }
}
