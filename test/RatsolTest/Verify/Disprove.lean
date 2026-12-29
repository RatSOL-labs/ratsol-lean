import Ratsol.Verify.Disprove
import Lean.Data.Json.Elab

/-!
# Looking for a counterexample

The parts of `disprove` that do not run the solver, run by `#guard`: the queries of a function's
report, and the counterexample a confirmed call becomes. The search itself, with `cvc5`, is run by
`ratsol verify` in ratsol-cli's tests.
-/

namespace RatsolTest.Verify.Disprove

open Lean (Json)
open Ratsol.Verify Ratsol.Spec

/-- A query, as `vc_meets` reports it. -/
def queryJson (script : String) : Json :=
  json% {script: $script, caller: "v0", value: "v1", args: ["v2"],
    storage: [{slot: 0, word: "v3"}], witnesses: []}

-- the queries of the open halves, in order; a query that is `null` or does not read is skipped
#guard (openQueries (json% {signature: "f(address)", status: "open", error: null,
    "open": [{requirement: "r1", goals: ["g1", "g2"], queries: [$(queryJson "s1"), null]},
             {requirement: "r2", goals: ["g3"], queries: [{script: "s3"}]},
             {requirement: "r3", goals: ["g4"], queries: [$(queryJson "s4")]}]})).map
    (·.script) == ["s1", "s4"]
-- a report without queries, or not open
#guard (openQueries (json% {"open": [{requirement: "r", goals: ["g"]}]})).isEmpty
#guard (openQueries (json% {signature: "f()", status: "proved", "open": []})).isEmpty

/-- `f(address,uint256)`, returning a `bool`. -/
def f : FunSpec where
  name := "f"
  params := [⟨.address, "to"⟩, ⟨.uint 256, "amount"⟩]
  returns := [.bool]
  entry := .selector 0
  requires := .tt
  revertsIf := .ff
  ensures := .tt
  updates := []

#guard describeViolation f .badReturn ==
  "reverts_if does not hold, but the call did not return a value of type bool"
#guard describeViolation f .wrongEvents ==
  "reverts_if does not hold and the call returned, but it did not emit exactly the events of emits"
#guard describeViolation f .notReverted == "reverts_if holds, but the call did not revert"

/-- A call that reverted with the selector of `Panic(uint256)`. -/
def cx : Ratsol.Replay.Counterexample where
  caller := ⟨5, by decide⟩
  value := .ofNat 0
  args := [7, 2 ^ 256 - 1]
  storage := [(.slot 1, 3), (.entry 0 7, 1), (.slot 1, 4), (.slot 2, 0), (.slot 3, 2 ^ 256),
    (.entry 0 9, 0), (.entry 0 5, 0)]
  witnesses := [11, 7, 11]

-- one word per place, the last one given, and none that is 0 (modulo 2^256); the values a
-- `forall` was tried on that are not shown otherwise, once each
#guard reportCounterexample f cx (.reverted (ByteArray.mk #[0x4e, 0x48, 0x7b, 0x71])) ==
  { requirement := "when reverts_if does not hold, the call must end normally, return a value \
      of type bool and ensures must hold",
    violation := "reverts_if does not hold, but the call reverted",
    caller := 5, value := 0, args := [("to", .address, 7), ("amount", .uint 256, 2 ^ 256 - 1)],
    storage := [{ slot := 0, key := some 7, word := 1 }, { slot := 1, word := 4 }],
    witnesses := [9, 11], revertData := some "0x4e487b71" }
-- the calldata is shown for `receive` and `fallback` only
#guard (reportCounterexample f cx .notReverted).calldata == none
#guard (reportCounterexample { f with entry := .receive } cx .notReverted).calldata == some "0x"
#guard (reportCounterexample { f with entry := .fallback [] false }
  { cx with calldata := ⟨#[0x12, 0xab]⟩ } .notReverted).calldata == some "0x12ab"
-- the requirement is the half the violation breaks
#guard (reportCounterexample f cx .notReverted).requirement ==
  "when reverts_if holds, the call must revert"

/-- A specification of a contract with the owner at slot 0 and an allowance from the owner to the
    caller, `m[owner][msg.sender]`, at slot 1. -/
def named : FunSpec :=
  let byOwner := .apart 2 1 (.field true ⟨0, 0, 20⟩) .sender
  { f with slots := .and byOwner (.apart 2 1 .sender (.param 0)) }

def checked : Checked := { contract := "C", slotsHyp := some 2, functions := [named], ghosts := [], invariant := .tt }

-- a key read from storage becomes a witness, once, and the caller and the arguments do not; with it,
-- the replay knows that the named entries are apart
#guard (withNamedKeys checked named { cx with storage := [(.slot 0, 13)] }).witnesses == [11, 7, 11, 13]
#guard
  let cx := { cx with storage := [(.slot 0, 13)] }
  let slots := Ratsol.Replay.slotsOf checked
  let cx' := withNamedKeys checked named cx
  named.slots.truth? slots 1 cx.candidates cx.env == none &&
    named.slots.truth? slots 1 cx'.candidates cx'.env == some true
#guard (withNamedKeys checked f cx).witnesses == cx.witnesses

/-- A contract whose address matters, with two immutables. -/
def deployed : Interface where
  contract := "C"
  vars := []
  selectors := []
  unselected := []
  immutables := [⟨"tag", .fixedBytes 4, 7⟩, ⟨"on", .bool, 9⟩]
  ownAddress := true

-- a model may choose bits a constructor cannot set: the replay gets the words of the values
#guard
  let word (id : Nat) := Ratsol.Yul.Lower.immutableWord id
  let cx := withImmutables deployed.immutables
    { cx with self := 3, immutables := [(word 7, 0x01020304 * 2 ^ 224 + 1), (word 9, 6)] }
  let r := reportCounterexample f cx .notReverted (iface := deployed)
  cx.immutables == [(word 7, 0x01020304 * 2 ^ 224), (word 9, 1)] && r.self == some 3 &&
    r.immutables == [("tag", .fixedBytes 4, 0x01020304), ("on", .bool, 1)]
-- the contract's address and an immutable that is an address are shown, so they are no witnesses; an
-- immutable of another type can have the value of one
#guard
  let word (id : Nat) := Ratsol.Yul.Lower.immutableWord id
  let iface := { deployed with immutables := [⟨"owner", .address, 7⟩, ⟨"cap", .uint 128, 9⟩] }
  let cx := withImmutables iface.immutables
    { cx with self := 3, immutables := [(word 7, 13), (word 9, 11)], witnesses := [3, 13, 11] }
  (reportCounterexample f cx .notReverted (iface := iface)).witnesses == [9, 11] &&
    (reportCounterexample f cx .notReverted).witnesses == [9, 3, 13, 11]

/-- An UNKNOWN result with two open functions. -/
def unknown : Result :=
  { status := .unknown, reason := some "2 of 2 functions not proved: f(address,uint256), g()",
    functions := [{ signature := "f(address,uint256)", status := "open" },
                  { signature := "g()", status := "open" }] }

def found : Counterexample := reportCounterexample f cx .notReverted

-- a counterexample makes the result DISPROVED, on its function only
#guard
  let r := withCounterexamples unknown 2 [("f(address,uint256)", found)] none
  r.status == .disproved && r.functions.map (·.counterexample) == [some found, none] &&
    r.reason == some "a call breaks the specification of 1 of 2 functions: f(address,uint256): \
      reverts_if holds, but the call did not revert"
-- a search that stopped keeps what it found before, and says why it stopped
#guard
  let r := withCounterexamples unknown 2 [("f(address,uint256)", found)] (some "no cvc5")
  r.status == .disproved && (r.reason.getD "").endsWith "\nno cvc5"
#guard
  let r := withCounterexamples unknown 2 [] (some "no cvc5")
  r.status == .unknown && r.functions == unknown.functions &&
    r.reason == some "2 of 2 functions not proved: f(address,uint256), g()\nno cvc5"
#guard
  let r := withCounterexamples unknown 2 [] none
  r.status == .unknown && r.reason == unknown.reason && r.functions == unknown.functions

end RatsolTest.Verify.Disprove
