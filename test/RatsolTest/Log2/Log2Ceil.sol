// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

import {Math} from "@openzeppelin/contracts/utils/math/Math.sol";

/// `log2` rounded up.
contract Log2Ceil {
    function log(uint256 a) external pure returns (uint256) {
        return Math.log2(a, Math.Rounding.Ceil);
    }
}
