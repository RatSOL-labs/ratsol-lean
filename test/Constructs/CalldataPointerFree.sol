// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

function wordsAt(uint256 position) pure returns (bytes calldata b) {
    assembly {
        b.offset := position
        b.length := 32
    }
}

contract CalldataPointerInFreeFunction {
    uint256 private total;

    function run(uint256 x) external {
        require(bytes32(wordsAt(36)) != 0);
        total = x;
    }
}
