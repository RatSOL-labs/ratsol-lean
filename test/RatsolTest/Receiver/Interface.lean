import Ratsol.Solc.CrossCheck

/-!
# Receiver example: state variables and selectors

What the proofs take as given about the interface of `src/Receiver.sol` in ratsol-examples: its
state variables, in declaration order, and the selector of each function they call. `lake exe
crossCheck` compares both with `solc`'s output for the contract and its mutant (`Receiver.json`,
`ReceiverBuggy.json`).
-/

namespace RatsolTest.Receiver

open Ratsol.Abi Ratsol.Layout Ratsol.Solc

def selReceived : Nat := 0x83a6deb5
def selFallbackCalls : Nat := 0x6dbdf9db

/-- Receiver's state variables, in declaration order. -/
def stateVars : List Decl := [⟨"received", .uint 256⟩, ⟨"fallbackCalls", .uint 256⟩]

/-- The storage the proofs use: `received` in slot 0, `fallbackCalls` in slot 1. -/
theorem stateVars_layout :
    (layout stateVars).map (fun p => (p.name, p.slot, p.offset))
      = [("received", 0, 0), ("fallbackCalls", 1, 0)] := by decide

/-- The facts above, for `lake exe crossCheck`: the state variables, and each selector constant with
the signature it stands for. -/
def handWritten : Expected where
  vars := stateVars
  selectors := [
    ("received()", selReceived),
    ("fallbackCalls()", selFallbackCalls)]

end RatsolTest.Receiver
