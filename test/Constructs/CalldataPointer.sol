// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

// Solidity code that reads calldata where inline assembly tells it to. Each `run` but the last reads
// bytes after its arguments, or an argument that is not a value of its type. Nothing here calls a builtin
// that reads calldata.

struct Pair {
    uint256 x;
    uint256 y;
}

struct Narrow {
    uint128 x;
}

struct Word {
    uint256 x;
}

contract CalldataArrayPointer {
    struct Item {
        uint256 value;
        bytes data;
    }

    uint256 private total;

    function run(uint128 x) external {
        Item[] calldata a;
        assembly {
            a.offset := 4
            a.length := 1
        }
        Item calldata item = a[0];
        item;
        total = x;
    }
}

contract CalldataFixedArrayPointer {
    uint256 private total;

    function run(uint256 x) external {
        uint256[2] calldata a;
        assembly {
            a := 4
        }
        require(a[1] != 0);
        total = x;
    }
}

contract CalldataPointerInModifier {
    uint256 private total;

    modifier checked() {
        Pair calldata p;
        assembly {
            p := 4
        }
        require(p.y != 0);
        _;
    }

    function run(uint256 x) external checked {
        total = x;
    }
}

abstract contract PairReader {
    function pairAt(uint256 position) internal pure returns (Pair calldata p) {
        assembly {
            p := position
        }
    }
}

contract CalldataPointerInherited is PairReader {
    uint256 private total;

    function run(uint256 x) external {
        require(pairAt(4).y != 0);
        total = x;
    }
}

// Calls `_store` with the number 4 for its struct.
contract FunctionPointerToCalldata {
    uint256 private total;

    function run(uint256) external {
        function(Pair calldata) internal store = _store;
        function(uint256) internal f;
        assembly {
            f := store
        }
        f(4);
    }

    function _store(Pair calldata p) internal {
        require(p.y != 0);
        total = p.x;
    }
}

// Calls `_store` with a `Narrow` for its `Word`, so that it reads all 256 bits of a `uint128`.
contract FunctionPointerToOtherStruct {
    uint256 private total;

    function run(Narrow calldata n) external {
        function(Word calldata) internal store = _store;
        function(Narrow calldata) internal f;
        assembly {
            f := store
        }
        f(n);
    }

    function _store(Word calldata w) internal {
        require(w.x > type(uint128).max);
        total = w.x;
    }
}

// Calldata structs passed around by Solidity alone, next to assembly that does not set them.
contract CalldataStructWithAssembly {
    uint256 private total;

    function run(Pair calldata p, Pair calldata q, bool first) external {
        uint256 t = _x(first ? p : q);
        assembly {
            t := or(t, 0)
        }
        total = t;
    }

    function _x(Pair calldata p) internal pure returns (uint256) {
        return p.x;
    }
}
