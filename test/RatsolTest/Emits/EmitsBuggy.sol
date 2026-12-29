// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.20;

contract EmitsBuggy {
    uint256 public fee;

    event FeePaid(address indexed payer, uint256 fee);
    event Paid(address indexed from, address indexed to, uint256 amount);
    event Tagged(bytes4 indexed tag, int64 delta, bool on, bytes20 note);
    event Reset();
    event Raised(uint256 fee);

    // Does not emit FeePaid.
    function pay(address to, uint128 amount) external {
        uint256 cost = fee;
        require(amount >= cost);
        emit Paid(msg.sender, to, amount - cost);
    }

    // The wrong flag for 0.
    function tag(bytes4 name, int64 delta, bytes20 note) external {
        emit Tagged(name, delta, delta <= 0, note);
    }

    // Emits Reset twice.
    function reset() external {
        fee = 0;
        emit Reset();
        emit Reset();
    }

    // Emits the event for 10 too.
    function raise(uint128 by) external returns (uint256 raised) {
        raised = fee + by;
        fee = raised;
        if (raised >= 10) emit Raised(raised);
    }

    // Emits an event.
    function quiet() external returns (bool) {
        emit Reset();
        return true;
    }
}
