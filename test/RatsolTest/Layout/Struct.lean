import Ratsol.Layout.Storage

/-!
# Storage layout of structs: examples

Each example is checked by the Lean kernel running `layout` (`decide`). The expected slots and
offsets are the ones `solc` 0.8.39 reports in `storageLayout` for the same declarations.
-/

namespace RatsolTest.Layout.Struct

open Ratsol.Abi Ratsol.Layout SolType

def structs : List StructDecl :=
  [⟨"C.Limits", [⟨"maxDebt", uint 128⟩, ⟨"paused", bool⟩, ⟨"keeper", address⟩]⟩,
   ⟨"C.Pair", [⟨"flag", bool⟩, ⟨"limits", struct "C.Limits"⟩, ⟨"last", uint 8⟩]⟩]

def places (ds : List Decl) : List (String × Nat × Nat) :=
  (layout ds structs).map fun p => (p.name, p.slot, p.offset)

-- The struct starts a new slot, and so does the variable after it.
example : places [⟨"a", bool⟩, ⟨"limits", struct "C.Limits"⟩, ⟨"b", bool⟩]
    = [("a", 0, 0), ("limits.maxDebt", 1, 0), ("limits.paused", 1, 16), ("limits.keeper", 2, 0),
      ("b", 3, 0)] := by decide

-- A struct inside a struct starts a new slot too, and so does the member after it.
example : places [⟨"p", struct "C.Pair"⟩, ⟨"b", bool⟩]
    = [("p.flag", 0, 0), ("p.limits.maxDebt", 1, 0), ("p.limits.paused", 1, 16),
      ("p.limits.keeper", 2, 0), ("p.last", 3, 0), ("b", 4, 0)] := by decide

-- A mapping to a struct takes one slot, whatever the struct.
example : places [⟨"m", mapping address (struct "C.Pair")⟩, ⟨"b", bool⟩]
    = [("m", 0, 0), ("b", 1, 0)] := by decide

example : (structLayout structs "C.Limits").map slotCount = some 2 := by decide
example : (structLayout structs "C.Pair").map slotCount = some 4 := by decide
example : structLayout structs "C.Other" = none := by decide

end RatsolTest.Layout.Struct
