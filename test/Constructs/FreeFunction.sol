// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

// A function outside any contract.

function max(uint256 a, uint256 b) pure returns (uint256) {
    return a > b ? a : b;
}

contract FreeFunction {
    uint256 private total;

    function run(uint256 a, uint256 b) external {
        total = max(a, b);
    }
}
