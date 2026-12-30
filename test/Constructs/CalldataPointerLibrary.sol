// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

struct Pair {
    uint256 x;
    uint256 y;
}

library Pairs {
    function at(uint256 position) internal pure returns (Pair calldata p) {
        assembly {
            p := position
        }
    }
}

contract CalldataPointerInLibrary {
    uint256 private total;

    function run(uint256 x) external {
        require(Pairs.at(4).y != 0);
        total = x;
    }
}
