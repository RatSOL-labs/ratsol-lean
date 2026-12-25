import Ratsol.Abi.Types

/-!
# Solidity types: names and sizes

Each example is checked by the Lean kernel (`decide`).
-/

namespace RatsolTest.Abi.Types

open Ratsol.Abi SolType

example : (mapping address (uint 256)).name = "mapping(address => uint256)" := by decide
example : (mapping address (mapping address bool)).name
    = "mapping(address => mapping(address => bool))" := by decide

example : ofElementaryName? "uint128" = some (uint 128) := by decide
example : ofElementaryName? "uint8" = some (uint 8) := by decide
example : ofElementaryName? "uint256" = some (uint 256) := by decide
example : ofElementaryName? "bytes1" = some (fixedBytes 1) := by decide
example : ofElementaryName? "bytes32" = some (fixedBytes 32) := by decide
example : ofElementaryName? "address" = some address := by decide
example : ofElementaryName? "bool" = some bool := by decide

-- Outside the subset, or not a name `solc` prints.
example : ofElementaryName? "uint" = none := by decide
example : ofElementaryName? "uint7" = none := by decide
example : ofElementaryName? "uint264" = none := by decide
example : ofElementaryName? "uint0" = none := by decide
example : ofElementaryName? "uint08" = none := by decide
example : ofElementaryName? "int256" = none := by decide
example : ofElementaryName? "bytes" = none := by decide
example : ofElementaryName? "bytes0" = none := by decide
example : ofElementaryName? "bytes04" = none := by decide
example : ofElementaryName? "bytes33" = none := by decide
example : ofElementaryName? "address payable" = none := by decide

-- The name of an elementary type reads back as the type: every width of `uintN` and `bytesN`.
example : ∀ n ∈ List.range 32,
    ofElementaryName? (uint (8 * (n + 1))).name = some (uint (8 * (n + 1))) := by decide
example : ∀ n ∈ List.range 32,
    ofElementaryName? (fixedBytes (n + 1)).name = some (fixedBytes (n + 1)) := by decide

example : (uint 128).storageSize = 16 := by decide
example : (uint 96).storageSize = 12 := by decide
example : (fixedBytes 4).storageSize = 4 := by decide
example : address.storageSize = 20 := by decide
example : bool.storageSize = 1 := by decide
example : (mapping address (uint 8)).storageSize = 32 := by decide

example : (mapping address (uint 256)).WellFormed := by decide
example : ¬ (mapping (mapping address bool) bool).WellFormed := by decide
example : ¬ (uint 12).WellFormed := by decide
example : ¬ (fixedBytes 0).WellFormed := by decide
example : ¬ (fixedBytes 33).WellFormed := by decide

-- The ABI word of a value: `bytes4(0x12345678)` is at the high end of the word, a number is itself.
example : (fixedBytes 4).encode 0x12345678
    = 0x1234567800000000000000000000000000000000000000000000000000000000 := by decide
example : (fixedBytes 32).encode 7 = 7 := by decide
example : (uint 64).encode 7 = 7 := by decide
example : encodeArgs [address, fixedBytes 31, bool] [5, 1, 1] = [5, 256, 1] := by decide

end RatsolTest.Abi.Types
