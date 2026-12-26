// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

// A library whose code becomes part of the contract.

library Math {
    function max(uint256 a, uint256 b) internal pure returns (uint256) {
        return a > b ? a : b;
    }
}

contract InternalLibrary {
    using Math for uint256;

    uint256 private total;

    function run(uint256 a, uint256 b) external {
        total = a.max(b);
    }
}
