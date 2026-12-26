# What `ratsol verify` says about each Solidity construct

One small contract per construct, each verified against two specifications: one it meets and one it does not. A `PROVED` in the column "Wrong", or a `DISPROVED` in the column "Correct", would be a wrong result.

No specification that a contract breaks is `PROVED`, and no correct contract is `DISPROVED`.

- **Correct** and **Wrong** are the results today, with the solver cvc5 at hand.
- **Should be** is the result a user should get for a construct in its present state of support: `PROVED / DISPROVED` for the two specifications if a specification can describe what the contract does, and `UNSUPPORTED` with the construct's name if it is not supported. `UNKNOWN` is never wrong, but it does not tell the user what stands in the way.
- For a contract that is refused, the specification makes no difference: it is refused before its specification is read. Only a loop or recursion in the constructor depends on it: it matters if there is an invariant. A specification cannot name a parameter of a type such as `string`, so those contracts have the closest one that can be written. Nor can it say that a call reverts because of another account, as in `EtherTransfer`, `InterfaceCall` and `TryCatch`.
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
| `require` with a custom error | `RequireCustomError` | PROVED | DISPROVED | as now |  |
| `revert` with a string | `RevertString` | PROVED | DISPROVED | as now |  |
| `require` with a string of several words | `RevertLongString` | PROVED | DISPROVED | as now |  |

### Arithmetic

| Construct | Contract | Correct | Wrong | Should be | Note |
|---|---|---|---|---|---|
| `unchecked` | `Unchecked` | PROVED | DISPROVED | as now |  |
| `/` | `Division` | PROVED | DISPROVED | as now |  |
| `%` | `Remainder` | PROVED | DISPROVED | as now |  |
| `a ** 2` | `Square` | UNKNOWN | DISPROVED | **PROVED / DISPROVED** | The proof stops at the `switch` on `a` in the power function `solc` writes |
| `2 ** n` | `PowerOfTwo` | PROVED | DISPROVED | as now |  |
| `>>` and `&` | `Shifts` | PROVED | DISPROVED | as now |  |
| narrowing conversion | `Truncation` | PROVED | DISPROVED | as now |  |
| `mulmod` | `MulMod` | PROVED | DISPROVED | as now |  |

### Data types

| Construct | Contract | Correct | Wrong | Should be | Note |
|---|---|---|---|---|---|
| `struct` in storage | `StructStorage` | UNSUPPORTED | UNSUPPORTED | as now |  |
| mapping to a `struct` | `StructInMapping` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `struct` in memory | `StructMemory` | PROVED | DISPROVED | as now |  |
| `struct` parameter | `StructParameter` | UNSUPPORTED | UNSUPPORTED | as now |  |
| fixed-size array in storage | `FixedArrayStorage` | UNSUPPORTED | UNSUPPORTED | as now |  |
| dynamic array in storage | `DynamicArrayStorage` | UNSUPPORTED | UNSUPPORTED | as now |  |
| array in memory | `ArrayMemory` | UNKNOWN | UNKNOWN | **PROVED / DISPROVED** | The proof does not find what was written to the memory it reads |
| array in memory, variable index | `IndexedArrayMemory` | UNKNOWN | DISPROVED | **PROVED / DISPROVED** | The proof does not find what was written to the memory it reads |
| array in memory made with `new` | `AllocatedArrayMemory` | UNKNOWN | UNKNOWN | **PROVED / DISPROVED** | The proof stops at `calldatacopy`, with which `solc` clears the array |
| array parameter | `ArrayParameter` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `string` in storage | `StringStorage` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `bytes` in storage | `BytesStorage` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `string` parameter | `StringParameter` | UNSUPPORTED | UNSUPPORTED | as now |  |
| returned `string` | `StringReturn` | UNKNOWN | DISPROVED | **PROVED / DISPROVED** | The proof stops at `mcopy`, with which `solc` copies the string |
| returned array | `ArrayReturn` | UNSUPPORTED | UNSUPPORTED | as now | `solc` copies the array with a loop, so the reason has no line |
| `enum` in storage | `EnumStorage` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `enum` parameter | `EnumParameter` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `enum` local variable | `EnumLocal` | PROVED | DISPROVED | as now |  |
| user-defined value type | `UserDefinedType` | UNSUPPORTED | UNSUPPORTED | as now |  |
| contract or interface type | `ContractType` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `constant` | `ConstantVariable` | UNSUPPORTED | UNSUPPORTED | **PROVED / DISPROVED** | A constant takes no storage, so there is nothing in it to refuse |
| `immutable` | `ImmutableVariable` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `transient` | `TransientVariable` | UNSUPPORTED | UNSUPPORTED | as now |  |
| mapping with `uint256` keys | `UintKeyMapping` | PROVED | DISPROVED | as now | A specification cannot read the mapping |
| nested mapping | `NestedMapping` | PROVED | DISPROVED | as now | A specification cannot read the mapping |
| mapping to `bool` | `BoolMapping` | PROVED | DISPROVED | as now | A specification cannot read the mapping |
| several return values | `SeveralReturns` | PROVED | DISPROVED | as now | A specification cannot say what they are |
| named return value | `NamedReturn` | PROVED | DISPROVED | as now |  |
| assignment of a tuple | `TupleSwap` | PROVED | DISPROVED | as now |  |
| `delete` | `DeleteVariable` | PROVED | DISPROVED | as now |  |

### Hashes and encoding

| Construct | Contract | Correct | Wrong | Should be | Note |
|---|---|---|---|---|---|
| `keccak256(abi.encode(...))` | `HashEncode` | PROVED | DISPROVED | as now | A specification cannot say what the hash is |
| `keccak256(abi.encodePacked(...))` | `HashEncodePacked` | PROVED | DISPROVED | as now | As above |
| `abi.decode` | `EncodeDecode` | UNKNOWN | DISPROVED | **PROVED / DISPROVED** | The proof does not find what was written to the memory it reads |
| `sha256` | `Sha256Hash` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `ecrecover` | `RecoverSigner` | UNSUPPORTED | UNSUPPORTED | as now |  |

### Inline assembly

| Construct | Contract | Correct | Wrong | Should be | Note |
|---|---|---|---|---|---|
| arithmetic | `AssemblyArithmetic` | PROVED | DISPROVED | as now |  |
| `sstore` to a variable | `AssemblyStorage` | PROVED | DISPROVED | as now |  |
| `sstore` to another slot | `AssemblyOtherSlot` | PROVED | DISPROVED | as now | A specification cannot mention the slot, so a proof says nothing about it |
| `mstore` and `mload` | `AssemblyMemory` | PROVED | DISPROVED | as now |  |
| `return` | `AssemblyReturn` | UNKNOWN | UNKNOWN | **PROVED / DISPROVED** | The proof does not find what was written to the memory it reads |
| `stop` | `AssemblyStop` | UNKNOWN | DISPROVED | **PROVED / DISPROVED** | The proof stops at `stop` |
| `revert` | `AssemblyRevert` | PROVED | DISPROVED | as now |  |
| `invalid` | `AssemblyInvalid` | PROVED | DISPROVED | as now | Counts as reverting, as `revert` does |
| `for` | `AssemblyLoop` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `calldataload` | `AssemblyCalldata` | UNSUPPORTED | UNSUPPORTED | as now |  |

### Contracts and libraries

| Construct | Contract | Correct | Wrong | Should be | Note |
|---|---|---|---|---|---|
| inheritance | `Inheritance` | UNSUPPORTED | UNSUPPORTED | as now |  |
| implementing an interface | `ImplementsInterface` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `receive` | `Receive` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `fallback` | `Fallback` | UNSUPPORTED | UNSUPPORTED | as now |  |
| initial value of a variable | `InitialValue` | PROVED | UNKNOWN | as now | No counterexample is looked for in a deployment |
| `payable` constructor | `PayableConstructor` | PROVED | UNKNOWN | as now | As above |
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
| `address(this)` | `OwnAddress` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `<address>.code.length` | `CodeLength` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `msg.data` | `MsgData` | UNSUPPORTED | UNSUPPORTED | as now |  |
| `msg.sig` | `MsgSig` | UNKNOWN | DISPROVED | **PROVED / DISPROVED** | The proof does not evaluate the selector's mask |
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
| `StructStorage` | `` state variable `point`: type `struct StructStorage.Point` is outside the supported subset (DataTypes.sol:12) `` |
| `StructInMapping` | `` state variable `points`: type `struct StructInMapping.Point` is outside the supported subset (DataTypes.sol:27) `` |
| `StructParameter` | `` function `run`: type `struct StructParameter.Point` is outside the supported subset (DataTypes.sol:59) `` |
| `FixedArrayStorage` | `` state variable `values`: type `uint256[3]` is outside the supported subset (DataTypes.sol:65) `` |
| `DynamicArrayStorage` | `` state variable `values`: type `uint256[]` is outside the supported subset (DataTypes.sol:75) `` |
| `ArrayParameter` | `` function `run`: type `uint256[]` is outside the supported subset (DataTypes.sol:115) `` |
| `StringStorage` | `` state variable `name`: type `string` is outside the supported subset (DataTypes.sol:121) `` |
| `BytesStorage` | `` state variable `data`: type `bytes` is outside the supported subset (DataTypes.sol:131) `` |
| `StringParameter` | `` function `run`: type `string` is outside the supported subset (DataTypes.sol:143) `` |
| `ArrayReturn` | `` the runtime code uses a loop, such as one that copies an array `` |
| `EnumStorage` | `` state variable `phase`: type `enum EnumStorage.Phase` is outside the supported subset (DataTypes.sol:163) `` |
| `EnumParameter` | `` function `run`: type `enum EnumParameter.Phase` is outside the supported subset (DataTypes.sol:180) `` |
| `UserDefinedType` | `` state variable `price`: type `UserDefinedType.Price` is outside the supported subset (DataTypes.sol:202) `` |
| `ContractType` | `` state variable `token`: type `contract IToken` is outside the supported subset (DataTypes.sol:216) `` |
| `ConstantVariable` | `` state variable `LIMIT`: constant state variables are outside the supported subset (DataTypes.sol:226) `` |
| `ImmutableVariable` | `` state variable `limit`: immutable state variables are outside the supported subset (DataTypes.sol:236) `` |
| `TransientVariable` | `` state variable `seen`: transient state variables are outside the supported subset (DataTypes.sol:246) `` |
| `Sha256Hash` | `` `sha256` (Encoding.sol:40) `` |
| `RecoverSigner` | `` `ecrecover` (Encoding.sol:50) `` |
| `AssemblyLoop` | `` a `for` loop in assembly (Assembly.sol:105) `` |
| `AssemblyCalldata` | `` reads calldata directly (calldataload (Assembly.sol:117)) `` |
| `Inheritance` | `` `Inheritance` inherits from other contracts, which is outside the supported subset (Contracts.sol:10) `` |
| `ImplementsInterface` | `` `ImplementsInterface` inherits from other contracts, which is outside the supported subset (Contracts.sol:20) `` |
| `Receive` | `` it has a `receive` function (Contracts.sol:35) `` |
| `Fallback` | `` it has a `fallback` function (Contracts.sol:47) `` |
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
| `OwnAddress` | `` `this` (Environment.sol:81) `` |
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
