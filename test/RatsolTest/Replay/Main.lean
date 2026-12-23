import Ratsol.Replay.Replay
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

/-!
# `lake exe counterexampleReplays`

Replays a counterexample for every mutant in ratsol-examples that has a specification, written by
hand from what the mutant gets wrong, and checks that `Ratsol.Replay.replay` confirms it: the mutant
violates its contract's specification on that call, in the expected way. The same call on the
correct contract must not be a violation. A few more calls check the other verdicts: a call the
statement is not about, and one on which a `forall` cannot be decided.

Each specification is read from its snapshot, `test/RatsolTest/<Contract>/<Contract>.spec`, and
checked against the contract's interface, so run this from the root of ratsol-lean. Exits non-zero
if a verdict is not the expected one.
-/

namespace RatsolTest.Replay.Main

open EvmYul EvmYul.Yul.Ast Ratsol.Spec Ratsol.Replay
open RatsolTest.Owner RatsolTest.Vault RatsolTest.Tally RatsolTest.Token RatsolTest.Range

def describeViolation : Violation → String
  | .notReverted => "violated: not reverted"
  | .reverted _ => "violated: reverted"
  | .failed => "violated: failed"
  | .badReturn => "violated: bad return"
  | .ensuresFails => "violated: ensures fails"

def describe : Verdict → String
  | .violated v => describeViolation v
  | .holds => "holds"
  | .unknown _ => "unknown"
  | .notACall _ => "not a call"

/-- The specification of contract `name`, from its snapshot, checked against `vars` and
    `selectors`. -/
def checked (name : String) (e : Ratsol.Solc.Expected) : IO Checked := do
  let text ← IO.FS.readFile s!"test/RatsolTest/{name}/{name}.spec"
  match checkText ⟨name, e.vars, e.selectors⟩ text with
  | .ok c => return c
  | .error msg => throw (IO.userError s!"{name}.spec: {msg}")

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
  let got := describe (replay k.code f k.cx)
  let ok := got == k.expected
  IO.println s!"{if ok then "PASS" else "FAIL"} {k.name}: {got}"
  return ok

def main : IO UInt32 := do
  let owner ← checked "Owner" RatsolTest.Owner.handWritten
  let vault ← checked "Vault" RatsolTest.Vault.handWritten
  let tally ← checked "Tally" RatsolTest.Tally.handWritten
  let token ← checked "Token" RatsolTest.Token.handWritten
  let range ← checked "Range" RatsolTest.Range.handWritten
  -- OwnerBuggy has no access check: bob sets the owner although alice is the owner.
  let ownerCx : Counterexample :=
    { caller := addr bob, value := .ofNat 0, args := [bob], storage := [(.slot 0, alice)] }
  -- VaultBuggy has no balance check: alice withdraws 2 from a balance of 1.
  let withdrawCx : Counterexample :=
    { caller := addr alice, value := .ofNat 0, args := [2], storage := [(.entry 0 alice, 1)] }
  -- VaultUncheckedDeposit wraps around: alice deposits 1 onto a full balance.
  let depositCx : Counterexample :=
    { caller := addr alice, value := .ofNat 1, args := [],
      storage := [(.entry 0 alice, 2 ^ 256 - 1)] }
  -- TallyBuggy adds the larger of x and cap: alice adds 10 with a cap of 5.
  let addCx : Counterexample :=
    { caller := addr alice, value := .ofNat 0, args := [10], storage := [(.slot 2, 5)] }
  -- TokenBuggy mints on a transfer to oneself: alice sends 3 of her 10 tokens to herself.
  let transferCx : Counterexample :=
    { caller := addr alice, value := .ofNat 0, args := [alice, 3],
      storage := [(.entry 0 alice, 10), (.slot 1, 10)] }
  -- RangeBuggy narrows the range: include(5) on [2, 8] sets high to 5.
  let includeCx : Counterexample :=
    { caller := addr alice, value := .ofNat 0, args := [5],
      storage := [(.slot 0, 2 + 8 * 2 ^ 128)] }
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
    ⟨"TokenBuggy transfer", tokenBuggyCode, token, "transfer(address,uint256)", transferCx,
      "violated: ensures fails"⟩,
    ⟨"Token transfer", tokenCode, token, "transfer(address,uint256)", transferCx, "unknown"⟩,
    ⟨"RangeBuggy include", rangeBuggyCode, range, "include(uint128)", includeCx,
      "violated: ensures fails"⟩,
    ⟨"Range include", rangeCode, range, "include(uint128)", includeCx, "holds"⟩,
    -- an argument that is not an address
    ⟨"OwnerBuggy setOwner, dirty address", ownerBuggyCode, owner, "setOwner(address)",
      { ownerCx with args := [2 ^ 160] }, "not a call"⟩,
    -- `requires low <= high` does not hold on [8, 2]
    ⟨"RangeBuggy include, low > high", rangeBuggyCode, range, "include(uint128)",
      { includeCx with storage := [(.slot 0, 8 + 2 * 2 ^ 128)] }, "not a call"⟩,
    -- a call that reverts as it should, on a mutant
    ⟨"VaultBuggy withdraw with value", vaultBuggyCode, vault, "withdraw(uint256)",
      { withdrawCx with value := .ofNat 1 }, "holds"⟩,
    -- a getter that returns the owner and keeps it
    ⟨"Owner owner", ownerCode, owner, "owner()", { ownerCx with args := [] }, "holds"⟩,
    -- the getter keeps every balance: true for the candidates, unknown for the rest
    ⟨"Vault balances", vaultCode, vault, "balances(address)",
      { withdrawCx with args := [alice] }, "unknown"⟩]
  let mut failures := 0
  for k in cases do
    unless ← runCase k do failures := failures + 1
  IO.println s!"{cases.length - failures}/{cases.length} replays as expected"
  return if failures == 0 then 0 else 1

end RatsolTest.Replay.Main

def main : IO UInt32 := RatsolTest.Replay.Main.main
