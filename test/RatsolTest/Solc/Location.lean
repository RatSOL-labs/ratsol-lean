import Ratsol.Solc.Location
import Lean.Data.Json.Elab

/-!
# From a node's `src` to a file and a line
-/

namespace RatsolTest.Solc.Location

open Lean (Json)
open Ratsol.Solc

def out : Json := json% {sources: {"a.sol": {id: 0}, "lib/b.sol": {id: 1}}}

def texts : List (String × ByteArray) := [("a.sol", "one\ntwo\n\nfour".toUTF8)]

/-- What a reason says about the place `src`. -/
def place (src : String) (texts := texts) : String :=
  (Sources.read out texts).at (json% {src: $src})

#guard sourceNames out == ["a.sol", "lib/b.sol"]

-- the first byte of a line, its last one (the line break itself), and an empty line
#guard ["0:1:0", "3:1:0", "4:1:0", "8:1:0", "9:4:0"].map place ==
  [" (a.sol:1)", " (a.sol:1)", " (a.sol:2)", " (a.sol:3)", " (a.sol:4)"]
-- offsets are in bytes: `é` has two
#guard place "3:1:0" [("a.sol", "é\nb".toUTF8)] == " (a.sol:2)"

-- without the text, or with one that is too short, the file alone
#guard place "4:1:1" == " (lib/b.sol)"
#guard place "99:1:0" == " (a.sol)"
-- nothing for a file that is not there, a node without a place, and no sources
#guard ["0:1:7", "-1:-1:-1", "0:1", ""].all (place · == "")
#guard (Sources.read out texts).at (json% {}) == ""
#guard Sources.at [] (json% {src: "0:1:0"}) == ""

end RatsolTest.Solc.Location
