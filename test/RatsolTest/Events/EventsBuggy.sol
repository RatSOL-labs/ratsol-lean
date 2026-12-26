// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.20;

contract EventsBuggy {
    mapping(address => uint256) public balances;
    uint256 public supply;
    bool public paused;
    address public owner;

    event Ping(uint256 value) anonymous;
    event Paused(bool paused);
    event Approval(address indexed owner, uint256 value);
    event OwnershipTransferred(address indexed from, address indexed to);
    event Transfer(address indexed from, address indexed to, uint256 value);
    event Moved(address indexed from, address indexed to, uint256 indexed value, uint256 left, uint256 held);

    constructor(uint256 initial) {
        owner = msg.sender;
        supply = initial;
        emit Transfer(address(0), msg.sender, initial);
        balances[msg.sender] = initial;
    }

    function ping(uint256 value) external {
        emit Ping(value);
    }

    function pause(bool to) external {
        require(msg.sender == owner, "not the owner");
        paused = to;
        emit Paused(to);
    }

    // An event without data.
    function transferOwnership(address to) external returns (uint256) {
        require(msg.sender == owner, "not the owner");
        emit OwnershipTransferred(owner, to);
        owner = to;
        return balances[to];
    }

    // The slot of an entry, the revert data and the returned word all come after an event.
    function transfer(address to, uint256 value) external returns (bool) {
        emit Approval(msg.sender, value);
        require(!paused, "paused");
        balances[msg.sender] -= value;
        emit Transfer(msg.sender, to, value);
        balances[to] = value;
        emit Moved(msg.sender, to, value, balances[msg.sender], balances[to]);
        return true;
    }
}
