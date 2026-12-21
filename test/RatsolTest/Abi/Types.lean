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
example : ofElementaryName? "address" = some address := by decide
example : ofElementaryName? "bool" = some bool := by decide

-- Outside the subset, or not a name `solc` prints.
example : ofElementaryName? "uint" = none := by decide
example : ofElementaryName? "uint7" = none := by decide
example : ofElementaryName? "uint264" = none := by decide
example : ofElementaryName? "uint0" = none := by decide
example : ofElementaryName? "uint08" = none := by decide
example : ofElementaryName? "int256" = none := by decide
example : ofElementaryName? "bytes32" = none := by decide
example : ofElementaryName? "address payable" = none := by decide

-- The name of an elementary type reads back as the type.
example : ∀ b ∈ [8, 16, 128, 160, 256], ofElementaryName? (uint b).name = some (uint b) := by decide

example : (uint 128).storageSize = 16 := by decide
example : address.storageSize = 20 := by decide
example : bool.storageSize = 1 := by decide
example : (mapping address (uint 8)).storageSize = 32 := by decide

example : (mapping address (uint 256)).WellFormed := by decide
example : ¬ (mapping (mapping address bool) bool).WellFormed := by decide
example : ¬ (uint 12).WellFormed := by decide

end RatsolTest.Abi.Types
