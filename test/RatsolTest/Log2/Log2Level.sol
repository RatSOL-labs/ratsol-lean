// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

import {Math} from "@openzeppelin/contracts/utils/math/Math.sol";

/// Two uses of `log2`: solc keeps it as a function. The level of a pool is the logarithm of its
/// size, stored after each deposit.
contract Log2Level {
    uint256 public size;
    uint256 public level;

    function deposit(uint256 amount) external returns (uint256) {
        size += amount;
        level = Math.log2(size);
        return level;
    }

    function levelOf(uint256 amount) external pure returns (uint256) {
        return Math.log2(amount);
    }
}
