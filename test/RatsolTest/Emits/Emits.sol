// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.20;

contract Emits {
    uint256 public fee;

    event FeePaid(address indexed payer, uint256 fee);
    event Paid(address indexed from, address indexed to, uint256 amount);
    event Tagged(bytes4 indexed tag, int64 delta, bool on, bytes20 note);
    event Reset();
    event Raised(uint256 fee);

    // The first event only if there is a fee.
    function pay(address to, uint128 amount) external {
        uint256 cost = fee;
        require(amount >= cost);
        if (cost != 0) emit FeePaid(msg.sender, cost);
        emit Paid(msg.sender, to, amount - cost);
    }

    // Values whose words are not the values themselves.
    function tag(bytes4 name, int64 delta, bytes20 note) external {
        emit Tagged(name, delta, delta < 0, note);
    }

    function reset() external {
        fee = 0;
        emit Reset();
    }

    // The condition and the argument are the returned value.
    function raise(uint128 by) external returns (uint256 raised) {
        raised = fee + by;
        fee = raised;
        if (raised > 10) emit Raised(raised);
    }

    function quiet() external pure returns (bool) {
        return true;
    }
}
