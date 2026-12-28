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

/// Replays one differential case on the EVM and compares it with what EVMYulLean computed: a call of
/// a program at TARGET, or the deployment of creation code.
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

    /// Deploys `c.code` followed by the constructor arguments `c.data` from `c.caller` with `c.value`
    /// wei. `ret` is the revert data if the deployment failed.
    function _deploy(Case memory c) internal returns (address addr, bytes memory ret, bytes32[] memory writes) {
        bytes memory init = bytes.concat(c.code, c.data);
        uint256 value = c.value;
        vm.deal(c.caller, value);
        vm.record();
        vm.prank(c.caller, c.caller);
        assembly {
            addr := create(value, add(init, 32), mload(init))
        }
        ret = _returndata();
        if (addr != address(0)) (, writes) = vm.accesses(addr);
    }

    function _returndata() private pure returns (bytes memory ret) {
        assembly {
            ret := mload(64)
            mstore(ret, returndatasize())
            returndatacopy(add(ret, 32), 0, returndatasize())
            mstore(64, add(add(ret, 32), returndatasize()))
        }
    }

    /// EVMYulLean deployed the code `expCode`, with non-zero storage `expSlots` -> `expVals`.
    function expectDeploy(Case memory c, bytes memory expCode, bytes32[] memory expSlots, bytes32[] memory expVals)
        internal
    {
        (address addr,, bytes32[] memory writes) = _deploy(c);
        require(addr != address(0), "EVM deployment failed, EVMYulLean succeeded");
        require(
            keccak256(addr.code) == keccak256(expCode),
            string.concat("deployed code: EVM ", vm.toString(addr.code), ", EVMYulLean ", vm.toString(expCode))
        );
        _expectStorage(addr, writes, expSlots, expVals);
    }

    /// EVMYulLean deployed the code, and then a call of the new contract with `data` ended with
    /// `expOk`, the return or revert data `expRet` and non-zero storage `expSlots` -> `expVals`.
    function expectDeployAndCall(
        Case memory c,
        bytes memory data,
        bool expOk,
        bytes memory expRet,
        bytes32[] memory expSlots,
        bytes32[] memory expVals
    ) internal {
        (address addr,, bytes32[] memory writes) = _deploy(c);
        require(addr != address(0), "EVM deployment failed, EVMYulLean succeeded");
        vm.record();
        vm.prank(c.caller, c.caller);
        (bool ok, bytes memory ret) = addr.call(data);
        require(ok == expOk, ok ? "EVM succeeded, EVMYulLean reverted" : "EVM reverted, EVMYulLean succeeded");
        require(
            keccak256(ret) == keccak256(expRet),
            string.concat("return data: EVM ", vm.toString(ret), ", EVMYulLean ", vm.toString(expRet))
        );
        _expectStorage(addr, writes, expSlots, expVals);
        (, writes) = vm.accesses(addr);
        _expectStorage(addr, writes, expSlots, expVals);
    }

    /// `target` holds `expSlots` -> `expVals`, and 0 in every other slot of `writes`.
    function _expectStorage(
        address target,
        bytes32[] memory writes,
        bytes32[] memory expSlots,
        bytes32[] memory expVals
    ) private view {
        for (uint256 i = 0; i < expSlots.length; i++) {
            _expectSlotAt(target, expSlots[i], expVals[i]);
        }
        for (uint256 i = 0; i < writes.length; i++) {
            bool found = false;
            for (uint256 j = 0; j < expSlots.length; j++) {
                if (expSlots[j] == writes[i]) found = true;
            }
            if (!found) _expectSlotAt(target, writes[i], bytes32(0));
        }
    }

    /// EVMYulLean's deployment reverted with revert data `expRet`.
    function expectDeployRevert(Case memory c, bytes memory expRet) internal {
        (address addr, bytes memory ret,) = _deploy(c);
        require(addr == address(0), "EVM deployment succeeded, EVMYulLean reverted");
        require(
            keccak256(ret) == keccak256(expRet),
            string.concat("revert data: EVM ", vm.toString(ret), ", EVMYulLean ", vm.toString(expRet))
        );
    }

    /// EVMYulLean's deployment stopped with an error the EVM has no equivalent for: always a difference.
    function expectDeployLeanError(Case memory c, string memory leanStatus) internal {
        (address addr,,) = _deploy(c);
        revert(string.concat("EVM ", addr != address(0) ? "deployed" : "reverted", ", EVMYulLean ", leanStatus));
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
        _expectSlotAt(TARGET, slot, expected);
    }

    function _expectSlotAt(address target, bytes32 slot, bytes32 expected) private view {
        bytes32 got = vm.load(target, slot);
        require(
            got == expected,
            string.concat(
                "slot ", vm.toString(slot), ": EVM ", vm.toString(got), ", EVMYulLean ", vm.toString(expected)
            )
        );
    }
}
