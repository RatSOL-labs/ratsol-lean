// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

// Bugs: approve swaps the two keys, and transferFrom leaves the allowance as it was.
contract AllowanceBuggy {
    mapping(address => uint256) public balances;
    mapping(address => mapping(address => uint256)) public allowance;
    uint256 public supply;
    address public owner;

    function approve(address spender, uint256 value) external returns (bool) {
        allowance[spender][msg.sender] = value;
        return true;
    }

    function increase(address spender, uint256 by) external {
        allowance[msg.sender][spender] += by;
    }

    function revokeForOwner(address spender) external {
        require(msg.sender == spender);
        allowance[owner][spender] = 0;
    }

    function transferFrom(address from, address to, uint256 value) external returns (bool) {
        require(allowance[from][msg.sender] >= value);
        balances[from] -= value;
        balances[to] += value;
        return true;
    }
}
