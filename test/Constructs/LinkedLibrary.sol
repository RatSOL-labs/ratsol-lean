// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

// A library that is deployed on its own and called with delegatecall.

library Math {
    function max(uint256 a, uint256 b) public pure returns (uint256) {
        return a > b ? a : b;
    }
}

contract LinkedLibrary {
    uint256 private total;

    function run(uint256 a, uint256 b) external {
        total = Math.max(a, b);
    }
}
