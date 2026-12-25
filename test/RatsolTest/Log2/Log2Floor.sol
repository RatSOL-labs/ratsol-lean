// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

import {Math} from "@openzeppelin/contracts/utils/math/Math.sol";

/// One use of `log2`: solc writes its body into the caller.
contract Log2Floor {
    function log(uint256 a) external pure returns (uint256) {
        return Math.log2(a);
    }
}
