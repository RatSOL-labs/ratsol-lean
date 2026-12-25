// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

/// Signed products, quotients and remainders. Each operation is used twice, so that solc keeps the
/// Yul function that checks it instead of writing its body in place.
contract SignedOps {
    int256 public wide;
    int24 public narrow;

    function mul(int256 y) external {
        wide = wide * y;
    }

    function mulBoth(int256 x, int256 y) external {
        wide = x * y;
    }

    function div(int256 y) external {
        wide = wide / y;
    }

    function divBoth(int256 x, int256 y) external {
        wide = x / y;
    }

    function mod(int256 y) external {
        wide = wide % y;
    }

    function modBoth(int256 x, int256 y) external {
        wide = x % y;
    }

    function mulNarrow(int24 y) external {
        narrow = narrow * y;
    }

    function mulNarrowBoth(int24 x, int24 y) external {
        narrow = x * y;
    }

    function divNarrow(int24 y) external {
        narrow = narrow / y;
    }

    function divNarrowBoth(int24 x, int24 y) external {
        narrow = x / y;
    }
}
