// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

// Allowances, a mapping inside a mapping, next to the balances they are about. `approve`, `increase`
// and `revokeForOwner` write one entry of `allowance`; `transferFrom` also reads and writes balances
// after it.
contract Allowance {
    mapping(address => uint256) public balances;
    mapping(address => mapping(address => uint256)) public allowance;
    uint256 public supply;
    address public owner;

    function approve(address spender, uint256 value) external returns (bool) {
        allowance[msg.sender][spender] = value;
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
        allowance[from][msg.sender] -= value;
        balances[from] -= value;
        balances[to] += value;
        return true;
    }
}
