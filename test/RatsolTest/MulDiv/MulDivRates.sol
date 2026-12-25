// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

import {Math} from "@openzeppelin/contracts/utils/math/Math.sol";

/// Constant divisors and factors: solc makes a `fun_mulDiv` for each combination of constants.
contract MulDivRates {
    function price(uint256 paid, uint256 bought) external pure returns (uint256) {
        return Math.mulDiv(paid, 1e18, bought);
    }

    function ratio(uint256 a, uint256 b) external pure returns (uint256) {
        return Math.mulDiv(1 << 96, a, b);
    }

    function scale(uint256 a, uint256 r) external pure returns (uint256) {
        return Math.mulDiv(a, r, 1 << 96);
    }

    function third(uint256 a, uint256 b) external pure returns (uint256) {
        return Math.mulDiv(a, b, 3);
    }

    function afterFee(uint256 amount) external pure returns (uint256) {
        return Math.mulDiv(9_970, amount, 10_000);
    }
}
