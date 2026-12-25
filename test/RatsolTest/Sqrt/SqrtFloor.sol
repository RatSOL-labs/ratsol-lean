// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

import {Math} from "@openzeppelin/contracts/utils/math/Math.sol";
/// A square root, rounded down.
contract SqrtFloor {
    function root(uint256 a) external pure returns (uint256) {
        return Math.sqrt(a);
    }
}
