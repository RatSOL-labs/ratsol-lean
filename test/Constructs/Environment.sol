// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

// What a call reads or does outside the contract's own storage.

interface IToken {
    function totalSupply() external view returns (uint256);
}

contract Child {}

contract BlockTimestamp {
    uint256 private total;

    function run(uint256 x) external {
        require(block.timestamp >= 1);
        total = x;
    }
}

contract BlockNumber {
    uint256 private total;

    function run(uint256 x) external {
        require(block.number >= 1);
        total = x;
    }
}

contract ChainId {
    uint256 private total;

    function run(uint256 x) external {
        require(block.chainid != 0);
        total = x;
    }
}

contract TxOrigin {
    uint256 private total;

    function run(uint256 x) external {
        require(tx.origin != address(0));
        total = x;
    }
}

contract GasLeft {
    uint256 private total;

    function run(uint256 x) external {
        require(gasleft() > 0);
        total = x;
    }
}

contract AccountBalance {
    uint256 private seen;
    uint256 private total;

    function run(uint256 x) external {
        seen = msg.sender.balance;
        total = x;
    }
}

contract OwnBalance {
    uint256 private seen;
    uint256 private total;

    function run(uint256 x) external {
        seen = address(this).balance;
        total = x;
    }
}

contract OwnAddress {
    uint256 private total;

    function run(uint256 x) external {
        require(msg.sender != address(this));
        total = x;
    }
}

contract CodeLength {
    uint256 private seen;
    uint256 private total;

    function run(uint256 x) external {
        seen = msg.sender.code.length;
        total = x;
    }
}

contract MsgData {
    uint256 private seen;
    uint256 private total;

    function run(uint256 x) external {
        seen = msg.data.length;
        total = x;
    }
}

contract MsgSig {
    uint256 private total;

    function run(uint256 x) external {
        require(msg.sig == 0xa444f5e9);
        total = x;
    }
}

contract EtherTransfer {
    uint256 private total;

    function run(uint256 x) external {
        payable(msg.sender).transfer(0);
        total = x;
    }
}

contract LowLevelCall {
    bool private succeeded;
    uint256 private total;

    function run(uint256 x) external {
        (succeeded,) = msg.sender.call("");
        total = x;
    }
}

contract StaticCall {
    bool private succeeded;
    uint256 private total;

    function run(uint256 x) external {
        (succeeded,) = msg.sender.staticcall("");
        total = x;
    }
}

contract DelegateCall {
    bool private succeeded;
    uint256 private total;

    function run(uint256 x) external {
        (succeeded,) = msg.sender.delegatecall("");
        total = x;
    }
}

contract InterfaceCall {
    uint256 private seen;
    uint256 private total;

    function run(uint256 x) external {
        seen = IToken(msg.sender).totalSupply();
        total = x;
    }
}

contract TryCatch {
    uint256 private seen;
    uint256 private total;

    function run(uint256 x) external {
        try IToken(msg.sender).totalSupply() returns (uint256 supply) {
            seen = supply;
        } catch {
            seen = 0;
        }
        total = x;
    }
}

contract NewContract {
    uint256 private total;

    function run(uint256 x) external {
        new Child();
        total = x;
    }
}

contract SelfDestruct {
    uint256 private total;

    function run(uint256 x) external {
        total = x;
        selfdestruct(payable(msg.sender));
    }
}
