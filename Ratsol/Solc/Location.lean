import Lean.Data.Json

/-!
# Where an AST node is in the source

`solc` gives each AST node its place as `<start>:<length>:<file>`: byte offsets into a source file,
and the file's `id` in the output. The output does not hold the text of the sources, so the line of a
node is known only if the text is given too (`Sources.read`). Without it, a place is the file alone.

Places are for the reasons of a result, for a person to read. No check depends on them.
-/

namespace Ratsol.Solc

open Lean (Json)

/-- One source file of the output. -/
structure SourceFile where
  /-- Its number in the places of AST nodes. -/
  id : Nat
  /-- The source unit's name, which is its path for `solc`. -/
  name : String
  /-- Its text, if it is known. -/
  text : Option ByteArray

/-- The source files of the output. Empty if places are not wanted. -/
abbrev Sources := List SourceFile

/-- The names of the source files in `solc`'s output. -/
def sourceNames (out : Json) : List String :=
  match out.getObjVal? "sources" with
  | .ok (.obj members) => members.toList.map (·.1)
  | _ => []

/-- The source files in `solc`'s output, with their texts as far as `texts` has them, by name. -/
def Sources.read (out : Json) (texts : List (String × ByteArray) := []) : Sources :=
  match out.getObjVal? "sources" with
  | .ok (.obj members) => members.toList.filterMap fun (name, j) =>
    match j.getObjVal? "id" >>= Json.getNat? with
    | .ok id => some { id, name, text := texts.lookup name }
    | .error _ => none
  | _ => []

/-- A place in a source file. -/
structure Location where
  file : SourceFile
  /-- In bytes, from the start of the file. -/
  offset : Nat

/-- Where the AST node `j` is, if it says so and the file is known. -/
def Sources.locate (s : Sources) (j : Json) : Option Location := do
  let src ← (j.getObjVal? "src" >>= Json.getStr?).toOption
  let [start, _, file] := src.splitOn ":" | none
  let id ← file.toNat?
  return { file := ← s.find? (·.id == id), offset := ← start.toNat? }

/-- The line, from 1, if the text is known and has the offset. -/
def Location.line? (l : Location) : Option Nat := do
  let text ← l.file.text
  guard (l.offset < text.size)
  return text.foldl (stop := l.offset) (init := 1) fun n b => if b == 10 then n + 1 else n

/-- `<file>:<line>`, or the file alone. -/
def Location.render (l : Location) : String :=
  match l.line? with
  | some n => s!"{l.file.name}:{n}"
  | none => l.file.name

/-- What a reason adds after naming the AST node `j`: ` (<file>:<line>)`, or nothing if the place is
    not known. -/
def Sources.at (s : Sources) (j : Json) : String :=
  match s.locate j with
  | some l => s!" ({l.render})"
  | none => ""

/-- Something in the source, as a reason names it. -/
structure Found where
  name : String
  /-- Its place, as `Sources.at` gives it. -/
  place : String := ""
  deriving DecidableEq, Repr

def Found.render (f : Found) : String := f.name ++ f.place

end Ratsol.Solc
