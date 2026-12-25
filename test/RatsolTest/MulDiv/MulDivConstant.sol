// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

import {Math} from "@openzeppelin/contracts/utils/math/Math.sol";

/// Every caller divides by the same constant: solc specializes `fun_mulDiv` for it.
contract MulDivConstant {
    function fee(uint256 amount, uint256 rate) external pure returns (uint256) {
        return Math.mulDiv(amount, rate, 10_000);
    }
}
