import Ratsol.Solc.CrossCheck

/-!
# Storage comparison: agreement and the differences it reports

Run by `#guard` when the file is built. Selector comparisons need the native keccak256, so
`lake exe crossCheck` exercises them on the examples' real outputs.
-/

namespace RatsolTest.Solc.CrossCheck

open Ratsol.Abi Ratsol.Layout Ratsol.Solc SolType

def vars : List Decl := [⟨"low", uint 128⟩, ⟨"high", uint 128⟩, ⟨"keeper", address⟩]

def entry (label typeLabel : String) (slot offset size : Nat) : StorageEntry :=
  { label, typeLabel, slot, offset, size }

def withStorage (storage : List StorageEntry) : Contract :=
  { source := "C.sol", name := "C", decls := ⟨vars, []⟩, constructorParams := .ok [], unselected := [],
    calldataReads := [],
    reported := ⟨storage, []⟩ }

def solcStorage : List StorageEntry :=
  [entry "low" "uint128" 0 0 16, entry "high" "uint128" 0 16 16, entry "keeper" "address" 1 0 20]

def oks (storage : List StorageEntry) : List Bool := (checkStorage (withStorage storage)).map (·.ok)

#guard oks solcStorage == [true, true, true]
-- A different offset, slot, type or name is a difference.
#guard oks [entry "low" "uint128" 0 0 16, entry "high" "uint128" 0 0 16,
  entry "keeper" "address" 1 0 20] == [true, false, true]
#guard oks [entry "low" "uint128" 0 0 16, entry "high" "uint128" 0 16 16,
  entry "keeper" "address" 2 0 20] == [true, true, false]
#guard oks [entry "low" "uint64" 0 0 16, entry "high" "uint128" 0 16 16,
  entry "keeper" "address" 1 0 20] == [false, true, true]
#guard oks [entry "high" "uint128" 0 0 16, entry "low" "uint128" 0 16 16,
  entry "keeper" "address" 1 0 20] == [false, false, true]
-- A variable on one side only is a difference.
#guard oks (solcStorage.take 2) == [true, true, false]
#guard oks (solcStorage ++ [entry "frozen" "bool" 1 20 1]) == [true, true, true, false]

end RatsolTest.Solc.CrossCheck
