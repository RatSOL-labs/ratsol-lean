// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.20;

contract ZeroAddress {
    address public owner;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    event Transfer(address indexed from, address indexed to, uint256 amount);

    function mint(address to, uint256 amount) external {
        require(to != address(0));
        balanceOf[to] += amount;
        emit Transfer(address(0), to, amount);
    }

    function burn(uint256 amount) external {
        balanceOf[msg.sender] -= amount;
        emit Transfer(msg.sender, address(0), amount);
    }

    function approve(address spender, uint256 amount) external {
        require(spender != address(0));
        allowance[msg.sender][spender] = amount;
    }

    function renounce() external {
        require(msg.sender == owner);
        owner = address(0);
    }

    function zeroBalance() external view returns (uint256) {
        return balanceOf[address(0)];
    }
}
