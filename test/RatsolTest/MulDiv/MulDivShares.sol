// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

import {Math} from "@openzeppelin/contracts/utils/math/Math.sol";

/// The share accounting of a vault, without its token: divisions inside and outside `unchecked`
/// blocks, whose check for a zero divisor solc keeps in one function, `checked_div_uint256`.
contract MulDivShares {
    uint256 public assets;
    uint256 public shares;

    function deposit(uint256 amount) external returns (uint256) {
        uint256 minted = Math.mulDiv(amount, shares + 1, assets + 1);
        assets += amount;
        shares += minted;
        return minted;
    }

    function price() external view returns (uint256) {
        return assets / shares;
    }
}
