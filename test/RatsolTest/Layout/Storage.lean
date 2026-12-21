import Ratsol.Layout.Storage

/-!
# Storage layout rule: examples

Each example is checked by the Lean kernel running `layout` (`decide`). The expected slots and
offsets are the ones `solc` 0.8.39 reports in `storageLayout` for the same declarations.
-/

namespace RatsolTest.Layout.Storage

open Ratsol.Abi Ratsol.Layout SolType

/-- The slot and offset of each variable. -/
def places (ds : List Decl) : List (String × Nat × Nat) :=
  (layout ds).map fun p => (p.name, p.slot, p.offset)

-- Two `uint128` share a slot; an `address` and a `bool` share the next one.
example : places [⟨"low", uint 128⟩, ⟨"high", uint 128⟩, ⟨"keeper", address⟩, ⟨"frozen", bool⟩]
    = [("low", 0, 0), ("high", 0, 16), ("keeper", 1, 0), ("frozen", 1, 20)] := by decide

-- A mapping takes a slot of its own.
example : places [⟨"counts", mapping address (uint 256)⟩, ⟨"total", uint 256⟩, ⟨"cap", uint 256⟩]
    = [("counts", 0, 0), ("total", 1, 0), ("cap", 2, 0)] := by decide

-- The variable after a mapping starts a new slot, and so does a mapping after a small variable.
example : places [⟨"a", bool⟩, ⟨"m", mapping address bool⟩, ⟨"b", bool⟩]
    = [("a", 0, 0), ("m", 1, 0), ("b", 2, 0)] := by decide

-- A variable that does not fit in what is left of a slot goes to the next one; a later, smaller
-- variable does not go back to fill the gap.
example : places [⟨"a", address⟩, ⟨"b", bool⟩, ⟨"c", uint 128⟩, ⟨"d", uint 8⟩]
    = [("a", 0, 0), ("b", 0, 20), ("c", 1, 0), ("d", 1, 16)] := by decide

-- Exactly 32 bytes fill a slot.
example : places [⟨"a", uint 128⟩, ⟨"b", uint 64⟩, ⟨"c", uint 64⟩, ⟨"d", uint 8⟩]
    = [("a", 0, 0), ("b", 0, 16), ("c", 0, 24), ("d", 1, 0)] := by decide

example : (findPlaced? (layout [⟨"a", uint 128⟩, ⟨"b", uint 128⟩]) "b").map
    (fun p => (p.field.slot, p.field.offset, p.field.size)) = some (0, 16, 16) := by decide

end RatsolTest.Layout.Storage
