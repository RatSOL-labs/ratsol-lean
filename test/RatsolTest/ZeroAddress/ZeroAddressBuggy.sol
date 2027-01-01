// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.20;

contract ZeroAddressBuggy {
    address public owner;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    event Transfer(address indexed from, address indexed to, uint256 amount);

    // Does not check the receiver.
    function mint(address to, uint256 amount) external {
        balanceOf[to] += amount;
        emit Transfer(address(0), to, amount);
    }

    // The addresses of the event are swapped.
    function burn(uint256 amount) external {
        balanceOf[msg.sender] -= amount;
        emit Transfer(address(0), msg.sender, amount);
    }

    // Does not check the spender.
    function approve(address spender, uint256 amount) external {
        allowance[msg.sender][spender] = amount;
    }

    // Keeps the owner.
    function renounce() external view {
        require(msg.sender == owner);
    }

    // The caller's balance.
    function zeroBalance() external view returns (uint256) {
        return balanceOf[msg.sender];
    }
}
