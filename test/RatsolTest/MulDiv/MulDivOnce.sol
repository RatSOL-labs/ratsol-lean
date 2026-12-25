// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

import {Math} from "@openzeppelin/contracts/utils/math/Math.sol";

/// One division in the whole contract: solc writes the check for a zero divisor into `fun_mulDiv`.
contract MulDivOnce {
    function quote(uint256 x, uint256 y, uint256 d) external pure returns (uint256) {
        return Math.mulDiv(x, y, d);
    }
}
