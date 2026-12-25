// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

import {Math} from "@openzeppelin/contracts/utils/math/Math.sol";
/// The first liquidity of a constant product pool, without its tokens. The contract also divides outside
/// `unchecked` blocks, so solc keeps one division helper, `checked_div_uint256`.
contract SqrtPool {
    uint256 public supply;

    function open(uint256 x, uint256 y) external returns (uint256) {
        require(supply == 0);
        uint256 minted = Math.sqrt(x * y);
        supply = minted;
        return minted;
    }

    function share(uint256 amount) external view returns (uint256) {
        return amount / supply;
    }
}
