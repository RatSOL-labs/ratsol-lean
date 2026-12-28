// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

// Ways to revert.

contract CustomError {
    error TooSmall(uint256 given, uint256 least);

    uint256 private total;

    function run(uint256 x) external {
        if (x < 10) revert TooSmall(x, 10);
        total = x;
    }
}

contract RequireCustomError {
    error Zero();

    uint256 private total;

    function run(uint256 x) external {
        require(x != 0, Zero());
        total = x;
    }
}

contract RevertString {
    uint256 private total;

    function run(uint256 x) external {
        if (x == 0) revert("zero");
        total = x;
    }
}

// The message takes more than one word.
contract RevertLongString {
    uint256 private total;

    function run(uint256 x) external {
        require(x != 0, "the amount must not be zero, since a call that does nothing is a mistake");
        total = x;
    }
}

contract CustomErrorWithArgument {
    uint256 private total;

    error TooLarge(uint256 x);

    function run(uint256 x) external {
        if (x > 100) revert TooLarge(x);
        total = x;
    }
}
