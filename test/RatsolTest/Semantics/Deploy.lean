import Ratsol.Yul.Deploy

/-!
# Data objects of a deployment

`creationObjects` takes the numbers `datasize` and `dataoffset` give from the creation and runtime
bytecode: the creation object is the whole creation bytecode, the runtime object its suffix. A
runtime bytecode that is not a suffix is an error, and so are two names with the same word.
`solcObjects` takes the names from the object notation.
-/

namespace RatsolTest.Semantics.Deploy

open EvmYul Ratsol.Yul

def creation : ByteArray := ⟨#[1, 2, 3, 4, 5]⟩

/-- The error message, if any. -/
def errorOf {α : Type} : Except String α → Option String
  | .ok _ => none
  | .error e => some e

-- "C" and "C_deployed" as the words their string literals denote.
#guard nameWord "C" == .ofNat (0x43 * 2 ^ 248)
#guard nameWord "C_deployed" == .ofNat (0x435f6465706c6f796564 * 2 ^ 176)
-- A name of 32 bytes is its own word; a longer one has the word of its last 32 bytes.
#guard nameWord "0123456789012345678901234567890A" ==
  .ofNat 0x3031323334353637383930313233343536373839303132333435363738393041
#guard nameWord "LongName0123456789012345678901234567890A" ==
  nameWord "0123456789012345678901234567890A"

#guard (creationObjects "C" "C_deployed" creation ⟨#[4, 5]⟩).toOption ==
  some [⟨.ofNat (0x43 * 2 ^ 248), .ofNat 0, .ofNat 5⟩,
    ⟨.ofNat (0x435f6465706c6f796564 * 2 ^ 176), .ofNat 3, .ofNat 2⟩]
-- The whole creation bytecode can be the runtime object (no constructor code), or none of it.
#guard (creationObjects "C" "D" creation creation).toOption.map (·.map (·.offset)) ==
  some [.ofNat 0, .ofNat 0]
#guard (creationObjects "C" "D" creation .empty).toOption.map (·.map (·.offset)) ==
  some [.ofNat 0, .ofNat 5]
#guard errorOf (creationObjects "C" "D" creation ⟨#[3, 4]⟩) ==
  some "the runtime bytecode is not at the end of the creation bytecode"
#guard errorOf (creationObjects "C" "D" ⟨#[4, 5]⟩ creation) ==
  some "the runtime bytecode is not at the end of the creation bytecode"
-- Names of any length, as long as their words differ.
#guard (creationObjects "CappedCounterWithLimit_35" "CappedCounterWithLimit_35_deployed" creation
    ⟨#[4, 5]⟩).toOption ==
  some [⟨nameWord "CappedCounterWithLimit_35", .ofNat 0, .ofNat 5⟩,
    ⟨nameWord "ppedCounterWithLimit_35_deployed", .ofNat 3, .ofNat 2⟩]
#guard errorOf (creationObjects "A0123456789012345678901234567890A" "B0123456789012345678901234567890A"
    creation ⟨#[5]⟩) ==
  some "the object names \"A0123456789012345678901234567890A\" and \
    \"B0123456789012345678901234567890A\" have the same word"

-- The names come from the object notation: the outer object and the one nested in it.
#guard (solcObjects "object \"C\" { code { } object \"C_deployed\" { code { } } }" creation
    ⟨#[4, 5]⟩).toOption ==
  some [⟨.ofNat (0x43 * 2 ^ 248), .ofNat 0, .ofNat 5⟩,
    ⟨.ofNat (0x435f6465706c6f796564 * 2 ^ 176), .ofNat 3, .ofNat 2⟩]
#guard (solcObjects "object \"C\" { code { } }" creation ⟨#[4, 5]⟩).toOption.isNone

end RatsolTest.Semantics.Deploy
