# What `ratsol verify` says about each Solidity construct

One small contract per construct, each verified against two specifications: one it meets and one it does not. A `PROVED` in the column "Wrong", or a `DISPROVED` in the column "Correct", would be a wrong result.

No specification that a contract breaks is `PROVED`, and no correct contract is `DISPROVED`.

- **Correct** and **Wrong** are the results today, with the solver cvc5 at hand.
- **Should be** is the result a user should get for a construct in its present state of support: `PROVED / DISPROVED` for the two specifications if a specification can describe what the contract does, and `UNSUPPORTED` with the construct's name if it is not supported. `UNKNOWN` is never wrong, but it does not tell the user what stands in the way.
- For a contract that is refused, the specification makes no difference: it is refused before its specification is read. Only a loop, recursion or inline assembly in the constructor depends on it: it matters if there is an invariant, except for `return` and `stop` in that assembly, which always do. A specification cannot name a parameter of a type such as `string`, so those contracts have the closest one that can be written. Nor can it say that a call reverts because of another account, as in `EtherTransfer`, `InterfaceCall` and `TryCatch`.
- The storage before a call is one that calls of the contract can leave: `push` reverts on an array longer than any call can make it.

`<Contract>.spec` is the correct specification. A line `<clause> // wrong: <other clause>` gives the wrong one, which has the other clause instead. To compare the tables with the results, build the core and run

```bash
python3 scripts/check_constructs.py            # every construct: about 40 minutes
python3 scripts/check_constructs.py ForLoop    # only the ones named
```

The table leaves out what the examples of [`ratsol-examples`](https://github.com/RatSOL-labs/ratsol-examples) and the tests next to it already cover: mappings from `address` to `uint256`, packed variables, integers of every width with and without a sign, `if`/`else`, `require`, `assert`, `payable` functions, constructor arguments and events.

## Results

### Control flow

| Construct | Contract | Correct | Wrong | Should be | Note |
|---|---|---|---|---|---|
| `for` | `ForLoop` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `for` with many iterations | `LongLoop` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `for` with a constant bound | `ConstantLoop` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `while` with `break` | `WhileLoop` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `do`/`while` | `DoWhileLoop` | UNSUPPORTED | UNSUPPORTED | as now |  |
| recursion | `Recursion` | UNSUPPORTED | UNSUPPORTED | as now |  |
| deep recursion | `DeepRecursion` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `c ? a : b` | `Ternary` | PROVED | DISPROVED | as now |  |
| short-circuit conditions | `ShortCircuit` | PROVED | DISPROVED | as now |  |
| early `return` | `EarlyReturn` | PROVED | DISPROVED | as now |  |
| modifier with a check | `OnlyOwnerModifier` | PROVED | DISPROVED | as now |  |
| modifier with code after `_` | `LockModifier` | PROVED | DISPROVED | as now |  |
| overloaded functions | `Overloaded` | PROVED | DISPROVED | as now |  |
| pointer to an internal function | `FunctionPointer` | PROVED | DISPROVED | as now |  |

### Reverts

| Construct | Contract | Correct | Wrong | Should be | Note |
|---|---|---|---|---|---|
| `revert` with a custom error | `CustomError` | PROVED | DISPROVED | as now |  |
| custom error with an argument | `CustomErrorWithArgument` | PROVED | DISPROVED | as now | A specification cannot say what the argument is |
| `require` with a custom error | `RequireCustomError` | PROVED | DISPROVED | as now |  |
| `revert` with a string | `RevertString` | PROVED | DISPROVED | as now |  |
| `require` with a string of several words | `RevertLongString` | PROVED | DISPROVED | as now |  |

### Arithmetic

| Construct | Contract | Correct | Wrong | Should be | Note |
|---|---|---|---|---|---|
| `unchecked` | `Unchecked` | PROVED | DISPROVED | as now |  |
| `/` | `Division` | PROVED | DISPROVED | as now |  |
| `%` | `Remainder` | PROVED | DISPROVED | as now |  |
| `a ** 2` | `Square` | PROVED | DISPROVED | as now | For a base of at most 306. For a larger one `solc`'s function has a loop, which is not supported |
| `2 ** n` | `PowerOfTwo` | PROVED | DISPROVED | as now |  |
| `>>` and `&` | `Shifts` | PROVED | DISPROVED | as now |  |
| narrowing conversion | `Truncation` | PROVED | DISPROVED | as now |  |
| `mulmod` | `MulMod` | PROVED | DISPROVED | as now |  |

### Data types

| Construct | Contract | Correct | Wrong | Should be | Note |
|---|---|---|---|---|---|
| `struct` in storage | `StructStorage` | PROVED | DISPROVED | as now |  |
| mapping to a `struct` | `StructInMapping` | PROVED | DISPROVED | as now |  |
| mapping to a `struct` next to a `sum` | `StructNextToSum` | PROVED | DISPROVED | as now |  |
| `struct` of five members returned | `ReturnedStruct` | PROVED | DISPROVED | as now |  |
| `struct` in memory | `StructMemory` | PROVED | DISPROVED | as now |  |
| `struct` parameter | `StructParameter` | PROVED | DISPROVED | as now |  |
| fixed-size array in storage | `FixedArrayStorage` | UNSUPPORTED | UNSUPPORTED | as now |  |
| dynamic array in storage | `DynamicArrayStorage` | UNSUPPORTED | UNSUPPORTED | as now |  |
| array in memory | `ArrayMemory` | PROVED | DISPROVED | as now |  |
| array in memory, variable index | `IndexedArrayMemory` | PROVED | DISPROVED | as now |  |
| array in memory made with `new` | `AllocatedArrayMemory` | PROVED | DISPROVED | as now |  |
| array parameter | `ArrayParameter` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `string` in storage | `StringStorage` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `bytes` in storage | `BytesStorage` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `string` parameter | `StringParameter` | UNSUPPORTED | UNSUPPORTED | as now |  |
| returned `string` | `StringReturn` | PROVED | DISPROVED | as now | A specification cannot say what the string is |
| returned array | `ArrayReturn` | UNKNOWN | DISPROVED | **PROVED / DISPROVED** | The proof stops at the loop with which `solc` copies the array |
| `enum` in storage | `EnumStorage` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `enum` parameter | `EnumParameter` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `enum` local variable | `EnumLocal` | PROVED | DISPROVED | as now |  |
| user-defined value type | `UserDefinedType` | UNSUPPORTED | UNSUPPORTED | as now |  |
| contract or interface type | `ContractType` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `constant` | `ConstantVariable` | PROVED | DISPROVED | as now | A specification gives the value, not the name |
| `public` `constant` | `PublicConstant` | PROVED | DISPROVED | as now | The specification covers its getter; for a `string`, it cannot say what the getter returns |
| `immutable` | `ImmutableVariable` | PROVED | DISPROVED | as now | What the constructor sets it to can be said in an invariant |
| `transient` | `TransientVariable` | UNSUPPORTED | UNSUPPORTED | as now |  |
| mapping with `uint256` keys | `UintKeyMapping` | PROVED | DISPROVED | as now | A specification cannot read the mapping |
| nested mapping | `NestedMapping` | PROVED | DISPROVED | as now | For `address` keys |
| mapping to `bool` | `BoolMapping` | PROVED | DISPROVED | as now | A specification cannot read the mapping |
| several return values | `SeveralReturns` | PROVED | DISPROVED | as now | The specification names them |
| named return value | `NamedReturn` | PROVED | DISPROVED | as now |  |
| assignment of a tuple | `TupleSwap` | PROVED | DISPROVED | as now |  |
| `delete` | `DeleteVariable` | PROVED | DISPROVED | as now |  |

### Hashes and encoding

| Construct | Contract | Correct | Wrong | Should be | Note |
|---|---|---|---|---|---|
| `keccak256(abi.encode(...))` | `HashEncode` | PROVED | DISPROVED | as now | A specification cannot say what the hash is |
| `keccak256(abi.encodePacked(...))` | `HashEncodePacked` | PROVED | DISPROVED | as now | As above |
| `abi.decode` | `EncodeDecode` | PROVED | DISPROVED | as now |  |
| `sha256` | `Sha256Hash` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `ecrecover` | `RecoverSigner` | UNSUPPORTED | UNSUPPORTED | as now |  |

### Inline assembly

| Construct | Contract | Correct | Wrong | Should be | Note |
|---|---|---|---|---|---|
| arithmetic | `AssemblyArithmetic` | PROVED | DISPROVED | as now |  |
| `sstore` to a variable | `AssemblyStorage` | PROVED | DISPROVED | as now |  |
| `sstore` to another slot | `AssemblyOtherSlot` | PROVED | DISPROVED | as now | A specification cannot mention the slot, so a proof says nothing about it |
| `mstore` and `mload` | `AssemblyMemory` | PROVED | DISPROVED | as now |  |
| `return` | `AssemblyReturn` | PROVED | DISPROVED | as now |  |
| `stop` | `AssemblyStop` | PROVED | DISPROVED | as now |  |
| `revert` | `AssemblyRevert` | PROVED | DISPROVED | as now |  |
| `invalid` | `AssemblyInvalid` | PROVED | DISPROVED | as now | Counts as reverting, as `revert` does |
| `for` | `AssemblyLoop` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `calldataload` | `AssemblyCalldata` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `returndatacopy` | `AssemblyReturnDataCopy` | UNSUPPORTED | UNSUPPORTED | as now | There is no return data, so on the EVM every call reverts. The model would copy a zero and go on |
| `mload` of memory that no gas pays for | `FarLoad` | UNSUPPORTED | UNSUPPORTED | as now | On the EVM every call runs out of gas, whatever it has. The model has no gas and would go on. The same holds for the next four |
| `log0` of such memory | `FarLog` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `return` of such memory | `FarReturn` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `mcopy` from such memory | `FarCopy` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `new bytes` with such a length | `FarAllocation` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `log0` of no bytes at such an address | `FarWithoutLength` | PROVED | DISPROVED | as now | Costs nothing on the EVM |
| calldata array set by assembly | `CalldataArrayPointer` | UNSUPPORTED | UNSUPPORTED | as now | A specification cannot mention calldata after the arguments: `run` reverts for every call without it, and not for every call with it. The same holds for the next six |
| calldata array of fixed size set by assembly | `CalldataFixedArrayPointer` | UNSUPPORTED | UNSUPPORTED | as now |  |
| calldata struct set by assembly in a modifier | `CalldataPointerInModifier` | UNSUPPORTED | UNSUPPORTED | as now |  |
| the same in a base contract | `CalldataPointerInherited` | UNSUPPORTED | UNSUPPORTED | as now |  |
| the same in a library | `CalldataPointerInLibrary` | UNSUPPORTED | UNSUPPORTED | as now |  |
| calldata `bytes` set by assembly in a free function | `CalldataPointerInFreeFunction` | UNSUPPORTED | UNSUPPORTED | as now |  |
| function pointer set by assembly, called with a number for a calldata struct | `FunctionPointerToCalldata` | UNSUPPORTED | UNSUPPORTED | as now |  |
| the same, called with another calldata struct | `FunctionPointerToOtherStruct` | UNSUPPORTED | UNSUPPORTED | as now | `run` reads all 256 bits of a `uint128`. It reverts for every valid argument, and not for one with higher bits set |
| calldata structs next to assembly that does not set them | `CalldataStructWithAssembly` | PROVED | DISPROVED | as now |  |
| `codesize` and `codecopy` in a constructor | `CodeCopyInConstructor` | UNSUPPORTED | UNSUPPORTED | as now | Whoever deploys the contract can send more bytes than a specification can mention, and leave any `fee`. The same holds for the next four |
| `codesize` alone in a constructor | `CodeSizeInConstructor` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `codesize` in a function that gives a base constructor its argument | `CodeSizeForBaseConstructor` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `mload` in a constructor with parameters | `MemoryInConstructor` | UNSUPPORTED | UNSUPPORTED | as now |  |
| memory array set by assembly in a modifier of such a constructor | `MemoryPointerInConstructor` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `sstore` in a constructor without parameters | `AssemblyInConstructor` | PROVED | DISPROVED | as now |  |
| assembly in a function, next to a constructor with parameters | `AssemblyNextToConstructor` | PROVED | DISPROVED | as now |  |
| `return` in a constructor | `ReturnInConstructor` | UNSUPPORTED | UNSUPPORTED | as now | The deployed code is what the constructor returns, and not the runtime code of `solc`, with or without an invariant. The same holds for the next five |
| the same, only if an argument is `true` | `ReturnInConstructorIf` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `stop` in a modifier of a constructor | `StopInModifierOfConstructor` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `return` in a function that gives a base constructor its argument | `ReturnForBaseConstructor` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `return` in what the constructor of a base contract calls through an override | `ReturnInOverride` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `stop` in a function that the constructor calls too | `ReturnInSharedFunction` | UNSUPPORTED | UNSUPPORTED | as now | `run` alone is as specified |
| `return` in a function, next to a constructor with other assembly | `ReturnInFunctionOnly` | PROVED | DISPROVED | as now |  |
| `returndatacopy` in a constructor | `ReturnDataCopyInConstructor` | UNSUPPORTED | UNSUPPORTED | as now | On the EVM every deployment fails |
| `log0` in a constructor, of memory that no gas pays for | `FarLogInConstructor` | UNSUPPORTED | UNSUPPORTED | as now | On the EVM every deployment fails |

### Contracts and libraries

| Construct | Contract | Correct | Wrong | Should be | Note |
|---|---|---|---|---|---|
| inheritance | `Inheritance` | PROVED | DISPROVED | as now |  |
| implementing an interface | `ImplementsInterface` | PROVED | DISPROVED | as now |  |
| `receive` | `Receive` | PROVED | DISPROVED | as now |  |
| `fallback` | `Fallback` | PROVED | DISPROVED | as now |  |
| `fallback(bytes calldata)` | `FallbackWithData` | UNSUPPORTED | UNSUPPORTED | as now | A specification cannot mention the calldata |
| initial value of a variable | `InitialValue` | PROVED | UNKNOWN | as now | No counterexample is looked for in a deployment |
| `payable` constructor | `PayableConstructor` | PROVED | UNKNOWN | as now | As above |
| contract with a long name | `CappedCounterWithLimit` | PROVED | UNKNOWN | as now | `solc` names the deployed object after the contract, in more than 32 bytes. The constructor breaks the wrong invariant: as above |
| loop in the constructor | `LoopInConstructor` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `layout at` | `StorageBaseSlot` | UNSUPPORTED | UNSUPPORTED | as now |  |
| library with `internal` functions | `InternalLibrary` | PROVED | DISPROVED | as now |  |
| library that is deployed on its own | `LinkedLibrary` | UNSUPPORTED | UNSUPPORTED | as now |  |
| free function | `FreeFunction` | PROVED | DISPROVED | as now |  |

### The block, balances and other contracts

| Construct | Contract | Correct | Wrong | Should be | Note |
|---|---|---|---|---|---|
| `block.timestamp` | `BlockTimestamp` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `block.number` | `BlockNumber` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `block.chainid` | `ChainId` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `tx.origin` | `TxOrigin` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `gasleft()` | `GasLeft` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `<address>.balance` | `AccountBalance` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `address(this).balance` | `OwnBalance` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `address(this)` | `OwnAddress` | PROVED | DISPROVED | as now |  |
| `<address>.code.length` | `CodeLength` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `msg.data` | `MsgData` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `msg.sig` | `MsgSig` | PROVED | DISPROVED | as now |  |
| `transfer` | `EtherTransfer` | UNSUPPORTED | UNSUPPORTED | as now | The specification cannot say when the call reverts |
| `call` | `LowLevelCall` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `staticcall` | `StaticCall` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `delegatecall` | `DelegateCall` | UNSUPPORTED | UNSUPPORTED | as now |  |
| call through an interface | `InterfaceCall` | UNSUPPORTED | UNSUPPORTED | as now | The specification cannot say when the call reverts |
| `try`/`catch` | `TryCatch` | UNSUPPORTED | UNSUPPORTED | as now | The specification cannot say when the call reverts |
| `new` | `NewContract` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `selfdestruct` | `SelfDestruct` | UNSUPPORTED | UNSUPPORTED | as now |  |

## What the reasons name

The reason of an `UNSUPPORTED` result names the construct, with its file and line. This is the part of each reason that does. The script compares it too.

| Contract | In the reason |
|---|---|
| `ForLoop` | `` a `for` loop (ControlFlow.sol:11) `` |
| `LongLoop` | `` a `for` loop (ControlFlow.sol:23) `` |
| `ConstantLoop` | `` a `for` loop (ControlFlow.sol:33) `` |
| `WhileLoop` | `` a `while` loop (ControlFlow.sol:43) `` |
| `DoWhileLoop` | `` a `do`/`while` loop (ControlFlow.sol:56) `` |
| `Recursion` | `` the recursive function `_twice` (ControlFlow.sol:70) `` |
| `DeepRecursion` | `` the recursive function `_twice` (ControlFlow.sol:85) `` |
| `FixedArrayStorage` | `` state variable `values`: type `uint256[3]` is outside the supported subset (DataTypes.sol:104) `` |
| `DynamicArrayStorage` | `` state variable `values`: type `uint256[]` is outside the supported subset (DataTypes.sol:114) `` |
| `ArrayParameter` | `` function `run`: type `uint256[]` is outside the supported subset (DataTypes.sol:154) `` |
| `StringStorage` | `` state variable `name`: type `string` is outside the supported subset (DataTypes.sol:160) `` |
| `BytesStorage` | `` state variable `data`: type `bytes` is outside the supported subset (DataTypes.sol:170) `` |
| `StringParameter` | `` function `run`: type `string` is outside the supported subset (DataTypes.sol:182) `` |
| `EnumStorage` | `` state variable `phase`: type `enum EnumStorage.Phase` is outside the supported subset (DataTypes.sol:202) `` |
| `EnumParameter` | `` function `run`: type `enum EnumParameter.Phase` is outside the supported subset (DataTypes.sol:219) `` |
| `UserDefinedType` | `` state variable `price`: type `UserDefinedType.Price` is outside the supported subset (DataTypes.sol:241) `` |
| `ContractType` | `` state variable `token`: type `contract IToken` is outside the supported subset (DataTypes.sol:255) `` |
| `TransientVariable` | `` state variable `seen`: transient state variables are outside the supported subset (DataTypes.sol:285) `` |
| `Sha256Hash` | `` `sha256` (Encoding.sol:40) `` |
| `RecoverSigner` | `` `ecrecover` (Encoding.sol:50) `` |
| `AssemblyLoop` | `` a `for` loop in assembly (Assembly.sol:105) `` |
| `AssemblyCalldata` | `` reads calldata directly (calldataload (Assembly.sol:117)) `` |
| `AssemblyReturnDataCopy` | `` `returndatacopy` in assembly (Assembly.sol:130) `` |
| `FarLoad` | `` `mload` in assembly (FarMemory.sol:11) `` |
| `FarLog` | `` `log0` in assembly (FarMemory.sol:22) `` |
| `FarReturn` | `` `return` in assembly (FarMemory.sol:33) `` |
| `FarCopy` | `` `mcopy` in assembly (FarMemory.sol:44) `` |
| `FarAllocation` | `` calldatacopy in the runtime code, which can come from `new` for an array (FarMemory.sol:53) `` |
| `CalldataArrayPointer` | `` sets a calldata variable in inline assembly (a.offset (CalldataPointer.sol:32), a.length (CalldataPointer.sol:33)) `` |
| `CalldataFixedArrayPointer` | `` sets a calldata variable in inline assembly (a (CalldataPointer.sol:47)) `` |
| `CalldataPointerInModifier` | `` sets a calldata variable in inline assembly (p (CalldataPointer.sol:60)) `` |
| `CalldataPointerInherited` | `` sets a calldata variable in inline assembly (p (CalldataPointer.sol:74)) `` |
| `CalldataPointerInLibrary` | `` sets a calldata variable in inline assembly (p (CalldataPointerLibrary.sol:12)) `` |
| `CalldataPointerInFreeFunction` | `` sets a calldata variable in inline assembly (b.offset (CalldataPointerFree.sol:6), b.length (CalldataPointerFree.sol:7)) `` |
| `FunctionPointerToCalldata` | `` has inline assembly (CalldataPointer.sol:95) and a pointer to a function with a calldata parameter or return value (_store (CalldataPointer.sol:93)) `` |
| `FunctionPointerToOtherStruct` | `` has inline assembly (CalldataPointer.sol:114) and a pointer to a function with a calldata parameter or return value (_store (CalldataPointer.sol:112), f (CalldataPointer.sol:117)) `` |
| `CodeCopyInConstructor` | `` reads the creation code in inline assembly (codesize (Deployment.sol:12), codecopy (Deployment.sol:13), codesize (Deployment.sol:13)) `` |
| `CodeSizeInConstructor` | `` reads the creation code in inline assembly (codesize (Deployment.sol:30)) `` |
| `CodeSizeForBaseConstructor` | `` reads the creation code in inline assembly (codesize (Deployment.sol:42)) `` |
| `MemoryInConstructor` | `` has parameters and can run inline assembly (Deployment.sol:65) `` |
| `MemoryPointerInConstructor` | `` has parameters and can run inline assembly (Deployment.sol:84) `` |
| `ReturnInConstructor` | `` ends the deployment in inline assembly (return (Deployment.sol:135)) `` |
| `ReturnInConstructorIf` | `` ends the deployment in inline assembly (return (Deployment.sol:154)) `` |
| `StopInModifierOfConstructor` | `` ends the deployment in inline assembly (stop (Deployment.sol:173)) `` |
| `ReturnForBaseConstructor` | `` ends the deployment in inline assembly (return (Deployment.sol:189)) `` |
| `ReturnInOverride` | `` ends the deployment in inline assembly (return (Deployment.sol:189)) `` |
| `ReturnInSharedFunction` | `` ends the deployment in inline assembly (stop (Deployment.sol:232)) `` |
| `ReturnDataCopyInConstructor` | `` `returndatacopy` in assembly (Deployment.sol:262) `` |
| `FarLogInConstructor` | `` `log0` in assembly (FarMemory.sol:64) `` |
| `FallbackWithData` | `` it has a `fallback` function (Contracts.sol:114) that takes the calldata as a parameter `` |
| `LoopInConstructor` | `` a `for` loop (Contracts.sol:80) `` |
| `StorageBaseSlot` | `` `StorageBaseSlot` sets its storage base slot (`layout at`), which is outside the supported subset (Contracts.sol:84) `` |
| `LinkedLibrary` | `` a call of a deployed library (LinkedLibrary.sol:16) `` |
| `BlockTimestamp` | `` `block.timestamp` (Environment.sol:16) `` |
| `BlockNumber` | `` `block.number` (Environment.sol:25) `` |
| `ChainId` | `` `block.chainid` (Environment.sol:34) `` |
| `TxOrigin` | `` `tx.origin` (Environment.sol:43) `` |
| `GasLeft` | `` `gasleft()` (Environment.sol:52) `` |
| `AccountBalance` | `` `<address>.balance` (Environment.sol:62) `` |
| `OwnBalance` | `` `<address>.balance` (Environment.sol:72) `` |
| `CodeLength` | `` `<address>.code` (Environment.sol:91) `` |
| `MsgData` | `` reads calldata directly (msg.data (Environment.sol:101)) `` |
| `EtherTransfer` | `` `transfer` (Environment.sol:119) `` |
| `LowLevelCall` | `` `call` (Environment.sol:129) `` |
| `StaticCall` | `` `staticcall` (Environment.sol:139) `` |
| `DelegateCall` | `` `delegatecall` (Environment.sol:149) `` |
| `InterfaceCall` | `` an external call (Environment.sol:159) `` |
| `TryCatch` | `` `try`/`catch` (Environment.sol:169) `` |
| `NewContract` | `` `new` (Environment.sol:182) `` |
| `SelfDestruct` | `` `selfdestruct` (Environment.sol:192) `` |
