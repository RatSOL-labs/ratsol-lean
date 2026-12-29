import Ratsol.Replay.Replay
import Ratsol.Verify.Model
import RatsolTest.Addresses
import RatsolTest.Owner.Code
import RatsolTest.Owner.Interface
import RatsolTest.Vault.Code
import RatsolTest.Vault.Interface
import RatsolTest.Tally.Code
import RatsolTest.Tally.Interface
import RatsolTest.Token.Code
import RatsolTest.Token.Interface
import RatsolTest.Range.Code
import RatsolTest.Range.Interface
import RatsolTest.Listing.Code
import RatsolTest.Listing.Interface
import RatsolTest.Position.Code
import RatsolTest.Position.Interface
import RatsolTest.ERC20.Code
import RatsolTest.ERC20.Interface
import RatsolTest.Events.Code
import RatsolTest.Events.Interface
import RatsolTest.Emits.Code
import RatsolTest.Emits.Interface
import RatsolTest.Allowance.Code
import RatsolTest.Allowance.Interface

/-!
# `lake exe counterexampleReplays`

Replays a counterexample for every mutant in ratsol-examples that has a specification, written by
hand from what the mutant gets wrong, and checks that `Ratsol.Replay.replay` confirms it: the mutant
violates its contract's specification on that call, in the expected way. The same call on the
correct contract must not be a violation. The same holds for `EventsBuggy`,
`EmitsBuggy` and `AllowanceBuggy`, the mutants of the contracts with events and with allowances in this
repository. A few more calls check the other verdicts: a call the
statement is not about, and one on which a `forall` cannot be decided. Specifications with an
invariant over a sum (Tally's, Token's and Vault's, Vault's again without the update of `withdrawn`,
and a smaller one of Vault's withdrawals written here) check that the sum is computed from the
storage before and after the call, that a storage in which the invariant does not hold is not a call
the statement is about, and that a storage with a slot the replay cannot name leaves the sum
unknown. Then, for every mutant but Listing's, ERC20's, `EventsBuggy`, `EmitsBuggy` and `AllowanceBuggy`, the model
cvc5 gave for a query of one of its open goals (`Ratsol.VC.Smt.query`) is read into a call (`Ratsol.Verify.counterexample`),
and the replay must confirm it too. Last, a model's entry of a mapping inside a mapping must be read
as the entry of the inner mapping at the slot keccak256 gives for it, and a model's sum over a
mapping larger than the entries it reads must be made up with entries for addresses the call does
not use.

Each specification is read from its snapshot, `test/RatsolTest/<Contract>/<Contract>.spec`, and
checked against the contract's interface, so run this from the root of ratsol-lean. Exits non-zero
if a verdict is not the expected one.
-/

namespace RatsolTest.Replay.Main

open EvmYul EvmYul.Yul.Ast Ratsol.Spec Ratsol.Replay
open RatsolTest.Owner RatsolTest.Vault RatsolTest.Tally RatsolTest.Token RatsolTest.Range
open RatsolTest.Listing RatsolTest.Position RatsolTest.ERC20 RatsolTest.Events
open RatsolTest.Allowance RatsolTest.Emits

def describeViolation : Violation → String
  | .notReverted => "violated: not reverted"
  | .reverted _ => "violated: reverted"
  | .failed => "violated: failed"
  | .badReturn => "violated: bad return"
  | .ensuresFails => "violated: ensures fails"
  | .wrongEvents => "violated: wrong events"
  | .invariantBroken => "violated: invariant broken"

def describe : Verdict → String
  | .violated v => describeViolation v
  | .holds => "holds"
  | .unknown _ => "unknown"
  | .notACall _ => "not a call"

/-- The specification of contract `name`, from its snapshot, checked against `vars`,
    `selectors` and `events`. -/
def checked (name : String) (e : Ratsol.Solc.Expected) : IO Checked := do
  let text ← IO.FS.readFile s!"test/RatsolTest/{name}/{name}.spec"
  let iface := { contract := name, vars := e.vars, selectors := e.selectors, unselected := [], events := e.events }
  match checkText iface text with
  | .ok c => return c
  | .error msg => throw (IO.userError s!"{name}.spec: {msg}")

/-- The specification `text` of contract `name`, checked against `vars` and `selectors`. -/
def checkedText (name text : String) (e : Ratsol.Solc.Expected) : IO Checked :=
  match checkText { contract := name, vars := e.vars, selectors := e.selectors, unselected := [] } text with
  | .ok c => return c
  | .error msg => throw (IO.userError s!"{name}: {msg}")

/-- Vault with the ghost variables `deposited` and `withdrawn` and the invariant
    that the balances are what was deposited and not withdrawn; without the `update` of
    `withdrawn` if not `withUpdate`. No `forall`, so that `ensures` can be decided. -/
def vaultWithGhosts (withUpdate : Bool) : String :=
  "spec Vault {
  ghost uint256 deposited = 0;
  ghost uint256 withdrawn = 0;
  invariant sum(balances) + withdrawn == deposited;
  function withdraw(uint256 amount) {
    reverts_if msg.value != 0;
    reverts_if balances[msg.sender] < amount;
    ensures balances[msg.sender] == old(balances[msg.sender]) - amount;
" ++ (if withUpdate then "    update withdrawn = withdrawn + amount;\n" else "") ++ "  }
  function deposit() {
    reverts_if balances[msg.sender] + msg.value > type(uint256).max;
    ensures balances[msg.sender] == old(balances[msg.sender]) + msg.value;
    update deposited = deposited + msg.value;
  }
  function balances(address a) returns (uint256) {
    reverts_if msg.value != 0;
    ensures result == balances[a];
  }
}
"

def addr (n : Nat) : AccountAddress := AccountAddress.ofUInt256 (.ofNat n)

/-- One replay: on `code`, the call `cx` to the function with signature `sig` of `c`. -/
structure Case where
  name : String
  code : YulContract
  spec : Checked
  sig : String
  cx : Counterexample
  expected : String

def runCase (k : Case) : IO Bool := do
  let some f := k.spec.functions.find? (·.signature == k.sig)
    | IO.println s!"FAIL {k.name}: no function {k.sig}"; return false
  let got := describe (replay k.code k.spec f k.cx)
  let ok := got == k.expected
  IO.println s!"{if ok then "PASS" else "FAIL"} {k.name}: {got}"
  return ok

def main : IO UInt32 := do
  let owner ← checked "Owner" RatsolTest.Owner.handWritten
  let vault ← checked "Vault" RatsolTest.Vault.handWritten
  let tally ← checked "Tally" RatsolTest.Tally.handWritten
  let token ← checked "Token" RatsolTest.Token.handWritten
  let range ← checked "Range" RatsolTest.Range.handWritten
  let listing ← checked "Listing" RatsolTest.Listing.handWritten
  let position ← checked "Position" RatsolTest.Position.handWritten
  let erc20 ← checked "ERC20" RatsolTest.ERC20.handWritten
  let events ← checked "Events" RatsolTest.Events.handWritten
  let emits ← checked "Emits" RatsolTest.Emits.handWritten
  let allowance ← checked "Allowance" RatsolTest.Allowance.handWritten
  let withdrawals ← checkedText "Vault" (vaultWithGhosts true) RatsolTest.Vault.handWritten
  let withdrawalsNoUpdate ← checkedText "Vault" (vaultWithGhosts false)
    RatsolTest.Vault.handWritten
  -- Vault's specification without the update of `withdrawn`, and the constants of the query of
  -- its open goal in `withdraw`
  let vaultLines := (← IO.FS.readFile "test/RatsolTest/Vault/Vault.spec").splitOn "\n"
  let vaultNoUpdate ← checkedText "Vault"
    ("\n".intercalate (vaultLines.filter fun l => (l.splitOn "update withdrawn").length == 1))
    RatsolTest.Vault.handWritten
  let vaultNoUpdateQuery : Ratsol.VC.Smt.Query :=
    .mk "" "v0" "v1" [some "v2"] [(.entry 0 ["v7"], "v8"), (.entry 0 ["v11"], "v12")] ["v9"]
      [some "v3", some "v4"] [(0, "v5")] none none none []
  -- OwnerBuggy has no access check: bob sets the owner although alice is the owner.
  let ownerCx : Counterexample :=
    { caller := addr bob, value := .ofNat 0, args := [bob], storage := [(.slot 0, alice)] }
  -- VaultBuggy has no balance check: alice withdraws 2 from a balance of 1. Her 1 wei is all that
  -- was deposited, and nothing was withdrawn, so the invariant holds before the call.
  let withdrawCx : Counterexample :=
    { caller := addr alice, value := .ofNat 0, args := [2], storage := [(.entry 0 alice, 1)],
      ghosts := [1, 0] }
  -- VaultUncheckedDeposit wraps around: alice deposits 1 onto a full balance, all that was
  -- deposited.
  let depositCx : Counterexample :=
    { caller := addr alice, value := .ofNat 1, args := [],
      storage := [(.entry 0 alice, 2 ^ 256 - 1)], ghosts := [2 ^ 256 - 1, 0] }
  -- TallyBuggy adds the larger of x and cap: alice adds 10 with a cap of 5. Every count and the
  -- total are 0, so the counts add up to the total before the call.
  let addCx : Counterexample :=
    { caller := addr alice, value := .ofNat 0, args := [10], storage := [(.slot 2, 5)] }
  -- TokenBuggy mints on a transfer to oneself: alice sends 3 of her 10 tokens to herself. Her 10
  -- tokens are the whole supply, so the invariant holds before the call.
  let transferCx : Counterexample :=
    { caller := addr alice, value := .ofNat 0, args := [alice, 3],
      storage := [(.entry 0 alice, 10), (.slot 1, 10)] }
  -- RangeBuggy narrows the range: include(5) on [2, 8] sets high to 5. The range is not empty, so
  -- the invariant holds before the call.
  let includeCx : Counterexample :=
    { caller := addr alice, value := .ofNat 0, args := [5],
      storage := [(.slot 0, 2 + 8 * 2 ^ 128)] }
  -- ListingTruncatedPrice wraps a price that does not fit: alice, the seller, raises the largest
  -- uint96 by 1.
  let raiseCx : Counterexample :=
    { caller := addr alice, value := .ofNat 0, args := [1],
      storage := [(.slot 0, alice + (2 ^ 96 - 1) * 2 ^ 160)] }
  -- ListingWrongTag takes the tag from the terms: with terms 2 the tag becomes 0, not 1.
  let describeCx : Counterexample :=
    { caller := addr alice, value := .ofNat 0, args := [1, 2], storage := [(.slot 0, alice)] }
  -- PositionBuggy ignores a loss: settle(-1) keeps the profit of 5. The keeper is in the upper bits of
  -- slot 1, above the two `int24` fields, which are 0.
  let settleCx : Counterexample :=
    { caller := addr alice, value := .ofNat 0, args := [2 ^ 256 - 1],
      storage := [(.slot 0, 5), (.slot 1, alice * 2 ^ 48)] }
  -- ERC20KeepsAllowance does not lower the allowance: bob, who may spend 5 of alice's 10 tokens, sends
  -- 3 to carol.
  let spendCx : Counterexample :=
    { caller := addr bob, value := .ofNat 0, args := [alice, carol, 3],
      storage := [(.entry (Ratsol.Verify.innerSlot 1 [alice]) bob, 5), (.entry 0 alice, 10)] }
  -- ERC20UncheckedAllowance does not check the allowance: bob, who has none, sends 3 of alice's 10
  -- tokens to carol.
  let noAllowanceCx : Counterexample := { spendCx with storage := [(.entry 0 alice, 10)] }
  -- EventsBuggy sets the receiver's balance to the value: alice sends 3 of her 10 tokens to bob, who
  -- holds 5. Their 15 tokens are the whole supply.
  let eventsCx : Counterexample :=
    { caller := addr alice, value := .ofNat 0, args := [bob, 3],
      storage := [(.entry 0 alice, 10), (.entry 0 bob, 5), (.slot 1, 15)] }
  -- EmitsBuggy gets the events of each function wrong: alice pays bob 5 with a fee of 2
  let payCx : Counterexample :=
    { caller := addr alice, value := .ofNat 0, args := [bob, 5], storage := [(.slot 0, 2)] }
  -- the tag 0x01020304, a delta of 0 and a note
  let tagCx : Counterexample := { payCx with args := [0x01020304, 0, 7] }
  let noArgsCx : Counterexample := { payCx with args := [] }
  -- the fee becomes 10
  let raiseCx' : Counterexample := { payCx with args := [8] }
  -- AllowanceBuggy swaps the keys of the allowance it sets: alice approves bob for 5.
  let approveCx : Counterexample :=
    { caller := addr alice, value := .ofNat 0, args := [bob, 5], storage := [] }
  -- It does not lower the allowance either: bob, who may move 5 of alice's 10 tokens, moves 3 to carol.
  let transferFromCx : Counterexample :=
    { caller := addr bob, value := .ofNat 0, args := [alice, carol, 3],
      storage := [(.entry (Ratsol.Verify.innerSlot 1 [alice]) bob, 5), (.entry 0 alice, 10),
        (.slot 2, 10)] }
  -- bob gives up the allowance of 5 that the owner, alice, gave him: a key read from storage
  let revokeCx : Counterexample :=
    { caller := addr bob, value := .ofNat 0, args := [bob],
      storage := [(.entry (Ratsol.Verify.innerSlot 1 [alice]) bob, 5), (.slot 3, alice)],
      witnesses := [alice] }
  let cases : List Case := [
    ⟨"OwnerBuggy setOwner", ownerBuggyCode, owner, "setOwner(address)", ownerCx,
      "violated: not reverted"⟩,
    ⟨"Owner setOwner", ownerCode, owner, "setOwner(address)", ownerCx, "holds"⟩,
    ⟨"VaultBuggy withdraw", vaultBuggyCode, vault, "withdraw(uint256)", withdrawCx,
      "violated: not reverted"⟩,
    ⟨"Vault withdraw", vaultCode, vault, "withdraw(uint256)", withdrawCx, "holds"⟩,
    ⟨"VaultUncheckedDeposit deposit", vaultUncheckedDepositCode, vault, "deposit()", depositCx,
      "violated: not reverted"⟩,
    ⟨"Vault deposit", vaultCode, vault, "deposit()", depositCx, "holds"⟩,
    ⟨"TallyBuggy add", tallyBuggyCode, tally, "add(uint256)", addCx, "violated: ensures fails"⟩,
    -- the correct contract: `ensures` has a `forall` over addresses, true for every candidate
    ⟨"Tally add", tallyCode, tally, "add(uint256)", addCx, "unknown"⟩,
    -- with a total of 1 and every count 0, the counts do not add up to the total: not a call the
    -- statement is about
    ⟨"TallyBuggy add, invariant broken before", tallyBuggyCode, tally, "add(uint256)",
      { addCx with storage := [(.slot 1, 1), (.slot 2, 5)] }, "not a call"⟩,
    ⟨"TokenBuggy transfer", tokenBuggyCode, token, "transfer(address,uint256)", transferCx,
      "violated: ensures fails"⟩,
    ⟨"Token transfer", tokenCode, token, "transfer(address,uint256)", transferCx, "unknown"⟩,
    ⟨"RangeBuggy include", rangeBuggyCode, range, "include(uint128)", includeCx,
      "violated: ensures fails"⟩,
    ⟨"Range include", rangeCode, range, "include(uint128)", includeCx, "holds"⟩,
    ⟨"ListingTruncatedPrice raise", listingTruncatedPriceCode, listing, "raise(uint96)", raiseCx,
      "violated: not reverted"⟩,
    ⟨"Listing raise", listingCode, listing, "raise(uint96)", raiseCx, "holds"⟩,
    ⟨"ListingWrongTag describe", listingWrongTagCode, listing, "describe(bytes4,bytes32)",
      describeCx, "violated: ensures fails"⟩,
    ⟨"Listing describe", listingCode, listing, "describe(bytes4,bytes32)", describeCx, "holds"⟩,
    -- an argument that is not a bytes4
    ⟨"Listing describe, dirty bytes4", listingCode, listing, "describe(bytes4,bytes32)",
      { describeCx with args := [2 ^ 32, 2] }, "not a call"⟩,
    ⟨"PositionBuggy settle", positionBuggyCode, position, "settle(int256)", settleCx,
      "violated: ensures fails"⟩,
    ⟨"Position settle", positionCode, position, "settle(int256)", settleCx, "holds"⟩,
    -- a negative tick, below the limit 0, and one less than `type(int24).min`
    ⟨"Position moveTick, negative", positionCode, position, "moveTick(int24)",
      { settleCx with args := [2 ^ 24 - 1] }, "holds"⟩,
    ⟨"Position shift, underflow", positionCode, position, "shift(int24)",
      { settleCx with args := [2 ^ 24 - 1], storage := [(.slot 1, alice * 2 ^ 48 + 2 ^ 23)] },
      "holds"⟩,
    ⟨"ERC20KeepsAllowance transferFrom", erc20KeepsAllowanceCode, erc20,
      "transferFrom(address,address,uint256)", spendCx, "violated: ensures fails"⟩,
    ⟨"ERC20 transferFrom", erc20Code, erc20, "transferFrom(address,address,uint256)", spendCx,
      "unknown"⟩,
    ⟨"ERC20UncheckedAllowance transferFrom", erc20UncheckedAllowanceCode, erc20,
      "transferFrom(address,address,uint256)", noAllowanceCx, "violated: not reverted"⟩,
    ⟨"ERC20SilentTransferFrom transferFrom", erc20SilentTransferFromCode, erc20,
      "transferFrom(address,address,uint256)", spendCx, "violated: wrong events"⟩,
    ⟨"ERC20 transferFrom without an allowance", erc20Code, erc20,
      "transferFrom(address,address,uint256)", noAllowanceCx, "holds"⟩,
    ⟨"EventsBuggy transfer", eventsBuggyCode, events, "transfer(address,uint256)", eventsCx,
      "violated: ensures fails"⟩,
    ⟨"Events transfer", eventsCode, events, "transfer(address,uint256)", eventsCx, "unknown"⟩,
    ⟨"Events ping", eventsCode, events, "ping(uint256)", { eventsCx with args := [3] }, "unknown"⟩,
    ⟨"EmitsBuggy pay, an event missing", emitsBuggyCode, emits, "pay(address,uint128)", payCx,
      "violated: wrong events"⟩,
    ⟨"Emits pay", emitsCode, emits, "pay(address,uint128)", payCx, "holds"⟩,
    -- without a fee, the event the mutant misses is not required
    ⟨"EmitsBuggy pay, no fee", emitsBuggyCode, emits, "pay(address,uint128)",
      { payCx with storage := [] }, "holds"⟩,
    ⟨"EmitsBuggy tag, a wrong argument", emitsBuggyCode, emits, "tag(bytes4,int64,bytes20)", tagCx,
      "violated: wrong events"⟩,
    ⟨"Emits tag", emitsCode, emits, "tag(bytes4,int64,bytes20)", tagCx, "holds"⟩,
    ⟨"Emits tag, a delta of -1", emitsCode, emits, "tag(bytes4,int64,bytes20)",
      { tagCx with args := [0x01020304, 2 ^ 64 - 1, 7] }, "holds"⟩,
    ⟨"EmitsBuggy reset, an event twice", emitsBuggyCode, emits, "reset()", noArgsCx,
      "violated: wrong events"⟩,
    ⟨"Emits reset", emitsCode, emits, "reset()", noArgsCx, "holds"⟩,
    ⟨"EmitsBuggy raise, the condition false", emitsBuggyCode, emits, "raise(uint128)", raiseCx',
      "violated: wrong events"⟩,
    ⟨"Emits raise, the condition false", emitsCode, emits, "raise(uint128)", raiseCx', "holds"⟩,
    ⟨"Emits raise, the condition true", emitsCode, emits, "raise(uint128)",
      { raiseCx' with args := [9] }, "holds"⟩,
    ⟨"EmitsBuggy quiet, an event too many", emitsBuggyCode, emits, "quiet()", noArgsCx,
      "violated: wrong events"⟩,
    ⟨"Emits quiet", emitsCode, emits, "quiet()", noArgsCx, "holds"⟩,
    ⟨"AllowanceBuggy approve", allowanceBuggyCode, allowance, "approve(address,uint256)", approveCx,
      "violated: ensures fails"⟩,
    ⟨"Allowance approve", allowanceCode, allowance, "approve(address,uint256)", approveCx, "unknown"⟩,
    ⟨"AllowanceBuggy transferFrom", allowanceBuggyCode, allowance,
      "transferFrom(address,address,uint256)", transferFromCx, "violated: ensures fails"⟩,
    ⟨"Allowance transferFrom", allowanceCode, allowance, "transferFrom(address,address,uint256)",
      transferFromCx, "unknown"⟩,
    ⟨"Allowance revokeForOwner", allowanceCode, allowance, "revokeForOwner(address)", revokeCx,
      "holds"⟩,
    -- an argument that is not an address
    ⟨"OwnerBuggy setOwner, dirty address", ownerBuggyCode, owner, "setOwner(address)",
      { ownerCx with args := [2 ^ 160] }, "not a call"⟩,
    -- the invariant `low <= high` does not hold on [8, 2]
    ⟨"RangeBuggy include, low > high", rangeBuggyCode, range, "include(uint128)",
      { includeCx with storage := [(.slot 0, 8 + 2 * 2 ^ 128)] }, "not a call"⟩,
    -- a call that reverts as it should, on a mutant
    ⟨"VaultBuggy withdraw with value", vaultBuggyCode, vault, "withdraw(uint256)",
      { withdrawCx with value := .ofNat 1 }, "holds"⟩,
    -- a getter that returns the owner and keeps it
    ⟨"Owner owner", ownerCode, owner, "owner()", { ownerCx with args := [] }, "holds"⟩,
    -- the getter keeps every balance: true for the candidates, unknown for the rest
    ⟨"Vault balances", vaultCode, vault, "balances(address)",
      { withdrawCx with args := [alice] }, "unknown"⟩,
    -- with a total supply of 11, the balances do not add up to it: not a call the statement is
    -- about
    ⟨"TokenBuggy transfer, invariant broken before", tokenBuggyCode, token,
      "transfer(address,uint256)",
      { transferCx with storage := [(.entry 0 alice, 10), (.slot 1, 11)] }, "not a call"⟩,
    -- alice withdraws her 1 wei, of 1 deposited: the sum after the call is 0, and 1 withdrawn
    ⟨"Vault withdraw, invariant kept", vaultCode, withdrawals, "withdraw(uint256)",
      { withdrawCx with args := [1] }, "holds"⟩,
    -- without the update of `withdrawn`, the sum drops and nothing makes up for it
    ⟨"Vault withdraw, invariant broken", vaultCode, withdrawalsNoUpdate, "withdraw(uint256)",
      { withdrawCx with args := [1] }, "violated: invariant broken"⟩,
    -- slot 7 is no slot of Vault's: whether it is the entry of some address is not known, so
    -- neither is the sum
    ⟨"Vault withdraw, unknown slot", vaultCode, withdrawals, "withdraw(uint256)",
      { withdrawCx with args := [1], storage := [(.entry 0 alice, 1), (.slot 7, 1)] },
      "unknown"⟩]
  -- the models cvc5 1.5.0 gave for queries of the mutants' open goals, with the constants the
  -- queries name for the call (the scripts are not needed to read a model)
  let model (q : Ratsol.VC.Smt.Query) (values : List (String × Int)) : Counterexample :=
    Ratsol.Verify.counterexample q values
  let max := 2 ^ 256 - 1
  let solved : List Case := [
    ⟨"OwnerBuggy setOwner, solver", ownerBuggyCode, owner, "setOwner(address)",
      model (.mk "" "v0" "v1" [some "v2"] [(.slot 0, "v3")] [] [] [] none none none [])
        [("v0", 0), ("v1", 0), ("v2", 0), ("v3", 1)],
      "violated: not reverted"⟩,
    -- the invariant holds before the call: nothing was deposited or withdrawn, and every balance is
    -- 0
    ⟨"VaultBuggy withdraw, solver", vaultBuggyCode, vault, "withdraw(uint256)",
      model (.mk "" "v0" "v1" [some "v2"] [(.entry 0 ["v7"], "v8")] [] [some "v3", some "v4"]
          [(0, "v5")] none none none [])
        [("v0", 0), ("v1", 0), ("v2", 1), ("v3", 0), ("v4", 0), ("v5", 0), ("v7", 0), ("v8", 0)],
      "violated: not reverted"⟩,
    -- the invariant holds before the call: the balance of 1 is all that was deposited
    ⟨"VaultUncheckedDeposit deposit, solver", vaultUncheckedDepositCode, vault, "deposit()",
      model (.mk "" "v0" "v1" [] [(.entry 0 ["v6"], "v7")] [] [some "v2", some "v3"] [(0, "v4")] none none none [])
        [("v0", 0), ("v1", max), ("v2", 1), ("v3", 0), ("v4", 1), ("v6", 0), ("v7", 1)],
      "violated: not reverted"⟩,
    -- with the invariant, the query names the sum of the counts before the call (v3): the
    -- caller, address 0, has a count of 1, as does the total, and TallyBuggy adds x = 2^256 - 1
    -- instead of the cap of 0, so the checked addition panics
    ⟨"TallyBuggy add, solver", tallyBuggyCode, tally, "add(uint256)",
      model (.mk "" "v0" "v1" [some "v2"] [(.slot 1, "v4"), (.entry 0 ["v6"], "v7"), (.slot 2, "v8")]
          [] [] [(0, "v3")] none none none [])
        [("v0", 0), ("v1", 0), ("v2", max), ("v3", 1), ("v4", 1), ("v6", 0), ("v7", 1), ("v8", 0)],
      "violated: reverted"⟩,
    -- the invariant holds before the call: the sum of the balances, 1, is the total supply
    ⟨"TokenBuggy transfer, solver", tokenBuggyCode, token, "transfer(address,uint256)",
      model (.mk "" "v0" "v1" [some "v2", some "v3"]
          [(.slot 1, "v5"), (.entry 0 ["v7"], "v8"), (.entry 0 ["v10"], "v11"),
            (.entry 0 ["v14"], "v15")] ["v12"] [] [(0, "v4")] none none none [])
        [("v0", 0), ("v1", 0), ("v2", 0), ("v3", 1), ("v4", 1), ("v5", 1), ("v7", 0), ("v8", 1),
          ("v10", 0), ("v11", 1), ("v14", 1), ("v15", 0), ("v12", 1)],
      "violated: ensures fails"⟩,
    -- the invariant holds before the call: low is 0 and high is 2^128 - 1, and x = 1 is inside
    ⟨"RangeBuggy include, solver", rangeBuggyCode, range, "include(uint128)",
      model (.mk "" "v0" "v1" [some "v2"] [(.slot 0, "v3"), (.slot 1, "v4")] [] [] [] none none none [])
        [("v0", 0), ("v1", 0), ("v2", 1), ("v3", (2 ^ 128 - 1) * 2 ^ 128), ("v4", 0)],
      "violated: ensures fails"⟩,
    -- pnl is `type(int256).min` and delta is -1: the sum is no `int256`, and nothing reverts
    ⟨"PositionBuggy settle, solver", positionBuggyCode, position, "settle(int256)",
      model (.mk "" "v0" "v1" [some "v2"] [(.slot 0, "v3"), (.slot 1, "v4")] [] [] [] none none none [])
        [("v0", 0), ("v1", 0), ("v2", 2 ^ 256 - 1), ("v3", 2 ^ 255), ("v4", 0)],
      "violated: not reverted"⟩,
    -- Vault without the update of `withdrawn`, against the correct contract: the model gives the
    -- ghost variables and the sum before the call, and `ensures` has a `forall` that cannot be
    -- decided, but the invariant is false after the call
    ⟨"Vault withdraw without the update, solver", vaultCode, vaultNoUpdate, "withdraw(uint256)",
      model vaultNoUpdateQuery
        [("v0", 0), ("v1", 0), ("v2", 1), ("v3", 1), ("v4", 0), ("v5", 1), ("v7", 0), ("v8", 1),
          ("v11", 1), ("v12", 0), ("v9", 1)],
      "violated: invariant broken"⟩,
    -- the same with 3 deposited and a sum of 3 before the call: 2 more than the entry it reads, for
    -- another address
    ⟨"Vault withdraw without the update, solver, sum made up", vaultCode, vaultNoUpdate,
      "withdraw(uint256)",
      model vaultNoUpdateQuery
        [("v0", 0), ("v1", 0), ("v2", 1), ("v3", 3), ("v4", 0), ("v5", 3), ("v7", 0), ("v8", 1),
          ("v11", 1), ("v12", 0), ("v9", 1)],
      "violated: invariant broken"⟩]
  let cases := cases ++ solved
  let mut failures := 0
  for k in cases do
    unless ← runCase k do failures := failures + 1
  IO.println s!"{cases.length - failures}/{cases.length} replays as expected"
  -- `m[5][6] = 9` for the mapping `m` at slot 0: the entry for 6 of the mapping at the slot of
  -- `m[5]`, with 5 a value for `forall` to try
  let nested := model (.mk "" "v0" "v1" [] [(.entry 0 ["v2", "v3"], "v4")] [] [] [] none none none [])
    [("v2", 5), ("v3", 6), ("v4", 9)]
  let inner := Ratsol.Layout.mappingSlot (.ofNat 0) (.ofNat 5)
  let nestedOk := nested.witnesses == [5] &&
    nested.storage.map (fun (p, w) => (p.key, w)) ==
      [(Ratsol.Layout.mappingSlot inner (.ofNat 6), 9)] &&
    Ratsol.Verify.innerSlot 0 [5] == inner.toNat
  IO.println s!"{if nestedOk then "PASS" else "FAIL"} a nested mapping's entry, from a model"
  -- a sum of 3 over entries of 1: an entry of 2 for the largest address the call does not use
  let madeUp := model vaultNoUpdateQuery
    [("v0", 0), ("v2", 1), ("v3", 3), ("v5", 3), ("v7", 0), ("v8", 1), ("v11", 1), ("v12", 0),
      ("v9", 1)]
  let madeUpOk := madeUp.ghosts == [3, 0] &&
    madeUp.storage == [(.entry 0 0, 1), (.entry 0 1, 0), (.entry 0 (2 ^ 160 - 1), 2)]
  IO.println s!"{if madeUpOk then "PASS" else "FAIL"} a sum made up with another address's entry"
  return if failures == 0 && nestedOk && madeUpOk then 0 else 1

end RatsolTest.Replay.Main

def main : IO UInt32 := RatsolTest.Replay.Main.main
