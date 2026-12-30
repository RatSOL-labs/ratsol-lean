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

def withStorage (storage : List StorageEntry) (vars := vars) (structs : List StructDecl := [])
    (reported : List (String × Nat × List StorageEntry) := []) : Contract :=
  { source := "C.sol", name := "C", decls := { vars, functions := [], structs },
    constructorParams := .ok [], unselected := [], events := [],
    calldataReads := [], calldataWrites := [], calldataPointers := [], assembly := [],
    reported := { storage, methods := [], structs := reported } }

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

/-! ## Structs -/

def limits : List StructDecl := [⟨"C.Limits", [⟨"maxDebt", uint 128⟩, ⟨"keeper", address⟩]⟩]

def limitsOf (path : String) (slot : Nat) (offset := 0) : List StorageEntry :=
  [entry (path ++ "maxDebt") "uint128" slot offset 16, entry (path ++ "keeper") "address" (slot + 1) 0 20]

/-- A struct variable and a mapping to the same struct, against what `solc` reports. -/
def structOks (storage : List StorageEntry) (reported : List (String × Nat × List StorageEntry)) :
    List Bool :=
  (checkStorage (withStorage storage
    [⟨"on", bool⟩, ⟨"limits", struct "C.Limits"⟩, ⟨"m", mapping address (struct "C.Limits")⟩]
    limits reported)).map (·.ok)

def inPlace : List StorageEntry :=
  entry "on" "bool" 0 0 1 :: limitsOf "limits." 1 ++
    [entry "m" "mapping(address => struct C.Limits)" 3 0 32]

#guard structOks inPlace [("struct C.Limits", 64, limitsOf "" 0)]
  == [true, true, true, true, true, true, true]
-- A different place, or size, of the struct in the mapping.
#guard structOks inPlace [("struct C.Limits", 64, limitsOf "" 0 (offset := 8))]
  == [true, true, true, true, true, false, true]
#guard structOks inPlace [("struct C.Limits", 96, limitsOf "" 0)]
  == [true, true, true, true, false, true, true]
-- A struct on one side only.
#guard structOks inPlace [] == [true, true, true, true, false]
#guard structOks inPlace [("struct C.Limits", 64, limitsOf "" 0), ("struct C.Other", 32, [])]
  == [true, true, true, true, true, true, true, false]

end RatsolTest.Solc.CrossCheck
