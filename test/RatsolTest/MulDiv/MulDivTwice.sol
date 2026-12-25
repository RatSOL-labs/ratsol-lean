// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

import {Math} from "@openzeppelin/contracts/utils/math/Math.sol";

/// Several divisions: solc keeps the check for a zero divisor in `wrapping_div_uint256`.
contract MulDivTwice {
    function quote(uint256 x, uint256 y, uint256 d) external pure returns (uint256) {
        return Math.mulDiv(x, y, d);
    }

    function root(uint256 x) external pure returns (uint256) {
        return Math.sqrt(x);
    }
}
