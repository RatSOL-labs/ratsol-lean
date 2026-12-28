/-!
# The words of the names in creation code

`datasize`, `dataoffset`, `setimmutable` and `loadimmutable` take a name, which `solc` writes as a string
literal. A literal is a word in EVMYulLean's AST, so the name of an object or of an immutable becomes
one too: its bytes, left-aligned.
-/

namespace Ratsol.Yul.Lower

/-- The word of at most 32 bytes, left-aligned (the first byte is the most significant). -/
def alignedWord (bs : List UInt8) : Nat :=
  (bs ++ List.replicate (32 - bs.length) 0).foldl (fun n (b : UInt8) => 256 * n + b.toNat) 0

/-- The word that stands for the object `name` in `datasize` and `dataoffset`: the bytes of the name,
    left-aligned as in any string literal, or the last 32 of them if there are more. `solc` ends the
    names of a contract's objects with a number, and that of the runtime object with `_deployed` too,
    so the end tells the two apart. Other names can share a word: `Ratsol.Yul.creationObjects`
    refuses two objects that do. -/
def objectWord (name : String) : Nat :=
  let bs := name.toUTF8.data.toList
  alignedWord (bs.drop (bs.length - 32))

/-- The word that stands for the immutable declared by the AST node `id` in `setimmutable` and
    `loadimmutable`: `solc` names it by that number, in decimal digits. -/
def immutableWord (id : Nat) : Nat := objectWord (toString id)

end Ratsol.Yul.Lower
