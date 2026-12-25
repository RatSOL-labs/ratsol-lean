// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

import {Math} from "@openzeppelin/contracts/utils/math/Math.sol";
/// A square root, rounded up.
contract SqrtCeil {
    function root(uint256 a) external pure returns (uint256) {
        return Math.sqrt(a, Math.Rounding.Ceil);
    }
}
