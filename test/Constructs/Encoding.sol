// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

// Hashes and ABI encoding.

contract HashEncode {
    bytes32 private hash;
    uint256 private total;

    function run(uint256 x) external {
        hash = keccak256(abi.encode(x, msg.sender));
        total = x;
    }
}

contract HashEncodePacked {
    bytes32 private hash;
    uint256 private total;

    function run(uint256 x) external {
        hash = keccak256(abi.encodePacked(msg.sender, uint8(1)));
        total = x;
    }
}

contract EncodeDecode {
    uint256 private total;

    function run(uint256 x) external {
        bytes memory data = abi.encode(x);
        total = abi.decode(data, (uint256));
    }
}

contract Sha256Hash {
    bytes32 private hash;
    uint256 private total;

    function run(uint256 x) external {
        hash = sha256(abi.encode(x));
        total = x;
    }
}

contract RecoverSigner {
    address private signer;
    uint256 private total;

    function run(bytes32 h, uint8 v, bytes32 r, bytes32 s, uint256 x) external {
        signer = ecrecover(h, v, r, s);
        total = x;
    }
}
