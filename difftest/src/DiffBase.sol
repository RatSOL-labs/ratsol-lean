// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

interface Vm {
    function etch(address, bytes calldata) external;
    function store(address, bytes32, bytes32) external;
    function load(address, bytes32) external view returns (bytes32);
    function deal(address, uint256) external;
    function prank(address msgSender, address txOrigin) external;
    function record() external;
    function accesses(address) external returns (bytes32[] memory reads, bytes32[] memory writes);
    function toString(bytes calldata) external pure returns (string memory);
    function toString(bytes32) external pure returns (string memory);
}

/// Replays one differential case on the EVM and compares it with what EVMYulLean computed.
abstract contract DiffBase {
    Vm internal constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    /// Same address as the contract in the EVMYulLean harness.
    address internal constant TARGET = address(0xC0DE);

    struct Case {
        bytes code;
        address caller;
        uint256 value;
        bytes data;
        bytes32[] slots;
        bytes32[] vals;
    }

    function _call(Case memory c) internal returns (bool ok, bytes memory ret, bytes32[] memory writes) {
        vm.etch(TARGET, c.code);
        for (uint256 i = 0; i < c.slots.length; i++) {
            vm.store(TARGET, c.slots[i], c.vals[i]);
        }
        vm.deal(c.caller, c.value);
        vm.record();
        vm.prank(c.caller, c.caller);
        (ok, ret) = TARGET.call{value: c.value}(c.data);
        (, writes) = vm.accesses(TARGET);
    }

    /// EVMYulLean succeeded with return data `expRet` and non-zero storage `expSlots` -> `expVals`.
    function expectSuccess(Case memory c, bytes memory expRet, bytes32[] memory expSlots, bytes32[] memory expVals)
        internal
    {
        (bool ok, bytes memory ret, bytes32[] memory writes) = _call(c);
        require(ok, "EVM reverted, EVMYulLean succeeded");
        require(
            keccak256(ret) == keccak256(expRet),
            string.concat("return data: EVM ", vm.toString(ret), ", EVMYulLean ", vm.toString(expRet))
        );
        for (uint256 i = 0; i < expSlots.length; i++) {
            _expectSlot(expSlots[i], expVals[i]);
        }
        // Slots the EVM wrote, or that were set before the call, must hold 0 unless EVMYulLean lists them.
        _expectZeroUnlessListed(writes, expSlots);
        _expectZeroUnlessListed(c.slots, expSlots);
    }

    /// EVMYulLean reverted with revert data `expRet`.
    function expectRevert(Case memory c, bytes memory expRet) internal {
        (bool ok, bytes memory ret,) = _call(c);
        require(!ok, "EVM succeeded, EVMYulLean reverted");
        require(
            keccak256(ret) == keccak256(expRet),
            string.concat("revert data: EVM ", vm.toString(ret), ", EVMYulLean ", vm.toString(expRet))
        );
    }

    /// EVMYulLean stopped with an error the EVM has no equivalent for; this is always a difference.
    function expectLeanError(Case memory c, string memory leanStatus) internal {
        (bool ok,,) = _call(c);
        revert(string.concat("EVM ", ok ? "succeeded" : "reverted", ", EVMYulLean ", leanStatus));
    }

    function _expectZeroUnlessListed(bytes32[] memory slots, bytes32[] memory listed) private view {
        for (uint256 i = 0; i < slots.length; i++) {
            bool found = false;
            for (uint256 j = 0; j < listed.length; j++) {
                if (listed[j] == slots[i]) found = true;
            }
            if (!found) _expectSlot(slots[i], bytes32(0));
        }
    }

    function _expectSlot(bytes32 slot, bytes32 expected) private view {
        bytes32 got = vm.load(TARGET, slot);
        require(
            got == expected,
            string.concat(
                "slot ", vm.toString(slot), ": EVM ", vm.toString(got), ", EVMYulLean ", vm.toString(expected)
            )
        );
    }
}
