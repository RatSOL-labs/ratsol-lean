import RatsolTest.Listing.Code
import Ratsol.Abi.Calldata
import RatsolTest.Outcome
import RatsolTest.Deployment

/-!
# Listing example: concrete scenarios

The same sixteen scenarios as `test/Listing.t.sol` in ratsol-examples, which runs them on the real EVM.
Run with `lake exe listingScenarios`; it exits with a non-zero code if any scenario fails.

Storage is set as three whole words: slot 0 is `seller + price * 2^160`, slot 1 is
`expiry + extensions * 2^64 + tag * 2^72`, slot 2 is `terms`. After a call the six fields are read
back from the same bits, `tag` as the number its four bytes write. In calldata and in return data a
`bytes4` is at the high end of its word (`bytes4Word`). Scenarios 1 to 15 start from storage they set;
16 deploys the contract with its creation code (`RatsolTest.deploy`) and calls the runtime code on the
storage the constructor left.
-/

open EvmYul EvmYul.Yul EvmYul.Yul.Ast RatsolTest RatsolTest.Listing Ratsol.Abi Ratsol.Yul

def check (failures : IO.Ref Nat) (name got expected : String) : IO Unit := do
  let ok := got = expected
  IO.println s!"{if ok then "PASS" else "FAIL"} {name}: {got}"
  unless ok do failures.modify (· + 1)

/-- The word of a `bytes4` in calldata and in return data. -/
def bytes4Word (x : Nat) : Nat := x * 2 ^ 224

/-- The six fields. -/
structure Fields where
  seller : Nat := alice
  price : Nat := 100
  expiry : Nat := 1000
  extensions : Nat := 3
  tag : Nat := 0xaabbccdd
  terms : Nat := 7

def Fields.show (f : Fields) : String :=
  s!"seller={f.seller} price={f.price} expiry={f.expiry} extensions={f.extensions} \
    tag={f.tag} terms={f.terms}"

def Fields.storage (f : Fields) : Storage :=
  (((∅ : Storage).insert (.ofNat 0) (.ofNat (f.seller + f.price * 2 ^ 160))).insert (.ofNat 1)
    (.ofNat (f.expiry + f.extensions * 2 ^ 64 + f.tag * 2 ^ 72))).insert (.ofNat 2) (.ofNat f.terms)

def Fields.read (σ : Storage) : Fields :=
  let w (k : Nat) := (σ.findD (.ofNat k) ⟨0⟩).toNat
  { seller := w 0 % 2 ^ 160, price := w 0 / 2 ^ 160, expiry := w 1 % 2 ^ 64,
    extensions := w 1 / 2 ^ 64 % 2 ^ 8, tag := w 1 / 2 ^ 72, terms := w 2 }

/-- Outcome of one call from `caller` on the storage `σ`: the fields afterwards and the return data. -/
def runOn (code : YulContract) (σ : Storage) (caller value : Nat) (calldata : ByteArray) : String :=
  let summary (s : Yul.State) : String :=
    match s.toSharedState.accountMap.find? contractAddr with
    | none => "no account"
    | some acc => s!"{(Fields.read acc.storage).show} \
        returndata={(EvmYul.uInt256OfByteArray s.toSharedState.H_return).toNat}"
  match callDispatcher 1000 .none
      (txStateWith code σ (AccountAddress.ofUInt256 (.ofNat caller)) (.ofNat value) calldata) with
  | .error (.Revert d) => showRevert d
  | .error (.YulHalt s _) => s!"Halt {summary s}"
  | .error e => s!"error {repr e}"
  | .ok (s, _) => s!"Ok {summary s}"

def run (code : YulContract) (f : Fields) (caller value selector : Nat) (args : List Nat) : String :=
  runOn code f.storage caller value (calldataOf selector args)

/-- The outcome of a call that ends normally with the fields `f`. -/
def halt (f : Fields) (returned : Nat := 0) : String := s!"Halt {f.show} returndata={returned}"

def main : IO UInt32 := do
  let failures ← IO.mkRef 0
  let check := check failures
  let listing : Compiled := ⟨listingYul, listingCreationBytes, listingRuntimeBytes⟩
  let f : Fields := {}
  -- 1. raise adds to the price, and the seller below it stays
  check "raise adds" (run listingCode f alice 0 selRaise [5]) (halt { f with price := 105 })
  -- 2. a price above the largest uint96 reverts with Panic(0x11)
  check "raise overflow reverts"
    (run listingCode { f with price := 2 ^ 96 - 1 } alice 0 selRaise [1]) panicOverflowRevert
  -- 3. anyone else reverts with Error("not seller")
  check "other cannot raise" (run listingCode f bob 0 selRaise [5]) notSellerRevert
  -- 4. an argument with bits above 95 is not a uint96
  check "dirty uint96 reverts" (run listingCode f alice 0 selRaise [2 ^ 96 + 5]) "Revert"
  -- 5. extend writes two fields of slot 1 and keeps the third
  check "extend writes expiry and extensions" (run listingCode f alice 0 selExtend [2 ^ 64 - 1])
    (halt { f with expiry := 2 ^ 64 - 1, extensions := 4 })
  -- 6. the same expiry again reverts with Error("not later")
  check "extend must be later" (run listingCode f alice 0 selExtend [1000]) notLaterRevert
  -- 7. the 256th extension reverts with Panic(0x11)
  check "extensions overflow reverts"
    (run listingCode { f with extensions := 255 } alice 0 selExtend [2000]) panicOverflowRevert
  -- 8. an argument with bits above 63 is not a uint64
  check "dirty uint64 reverts" (run listingCode f alice 0 selExtend [2 ^ 64 + 2000]) "Revert"
  -- 9. describe writes the tag and the terms, and keeps the fields below the tag
  check "describe writes tag and terms"
    (run listingCode f alice 0 selDescribe [bytes4Word 0x01020304, 2 ^ 256 - 1])
    (halt { f with tag := 0x01020304, terms := 2 ^ 256 - 1 })
  -- 10. an argument with bits after the first four bytes is not a bytes4
  check "dirty bytes4 reverts"
    (run listingCode f alice 0 selDescribe [bytes4Word 0x01020304 + 1, 9]) "Revert"
  -- 11. isTagged compares the four bytes
  check "isTagged true" (run listingCode f bob 0 selIsTagged [bytes4Word 0xaabbccdd]) (halt f 1)
  check "isTagged false" (run listingCode f bob 0 selIsTagged [bytes4Word 0xaabbccde]) (halt f 0)
  -- 12. getters, called by bob
  check "getter seller" (run listingCode f bob 0 selSeller []) (halt f alice)
  check "getter price" (run listingCode f bob 0 selPrice []) (halt f 100)
  check "getter expiry" (run listingCode f bob 0 selExpiry []) (halt f 1000)
  check "getter extensions" (run listingCode f bob 0 selExtensions []) (halt f 3)
  check "getter tag" (run listingCode f bob 0 selTag []) (halt f (bytes4Word 0xaabbccdd))
  check "getter terms" (run listingCode f bob 0 selTerms []) (halt f 7)
  -- 13. describe is not payable
  check "describe with value reverts"
    (run listingCode f alice 1 selDescribe [bytes4Word 1, 9]) "Revert"
  -- 14. mutant: a price above the largest uint96 wraps around
  check "mutant: raise wraps"
    (run listingTruncatedPriceCode { f with price := 2 ^ 96 - 1 } alice 0 selRaise [1])
    (halt { f with price := 0 })
  -- 15. mutant: the tag is the first four bytes of the terms
  check "mutant: tag from the terms"
    (run listingWrongTagCode f alice 0 selDescribe
      [bytes4Word 0x01020304, bytes4Word 0x05060708 + 9])
    (halt { f with tag := 0x05060708, terms := bytes4Word 0x05060708 + 9 })
  -- 16. alice deploys: she is the seller, and every other field is 0
  check "constructor sets the seller"
    (deployThen listing listingCreation alice 0 (abiWords [])
      (runOn listingCode · bob 0 (calldataOf selSeller [])))
    (halt ⟨alice, 0, 0, 0, 0, 0⟩ alice)
  let n ← failures.get
  IO.println s!"{22 - n}/22 checks passed (16 scenarios)"
  return (if n = 0 then 0 else 1)
