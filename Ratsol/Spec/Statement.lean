import Ratsol.Abi.Calldata
import Ratsol.Spec.Resolve
import Ratsol.Spec.Sha256
import Ratsol.Yul.Harness

/-!
# From a specification to theorem statements

`translate` turns the text of a specification into one proposition per specified function: the
theorem that the contract's runtime code meets that function's specification. `Meets` says that all
of them hold. Everything here is a Lean definition the kernel evaluates; a proof of `Meets` is a
proof about the code `solc` produced, read by `Ratsol.Yul.readRuntime`.

For a function `f(T₁ x₁, ..., Tₙ xₙ)` with selector `sel` and code `code`, the statement is

```
∀ σ caller value, ∀ x₁ < bound T₁, ..., ∀ xₙ < bound Tₙ,
  requires →
  let r := call code σ caller value sel [w₁, ..., wₙ]
  (reverts_if → r reverts) ∧
  (¬ reverts_if → ∃ σ', r ends normally with storage σ' ∧ ensures)
```

where `wᵢ` is the ABI word of `xᵢ`: `xᵢ` itself, except for a negative `intN`, whose sign fills the
bits above the `N`, and a `bytesN`, whose bytes are at the high end of the word (`SolType.encode`).
`requires` and `reverts_if` are read in the storage `σ` before the call, and `ensures` in `σ'` (and
`σ` under `old`). So the call reverts exactly when `reverts_if` holds: a function that always reverts
fails the second part, one that never does fails the first. A parameter or a return value of a struct type
counts as its members, one after the other, as the ABI encodes them. A call that does not revert must end
normally (with `stop`, `return` or the end of the code), not with another exception or by running out
of fuel. For a function that returns values of the types `T₁, ..., Tₖ`, it must also return `k` words, the
ABI encodings of some `r₁ < bound T₁`, ..., `rₖ < bound Tₖ`, and these are the return values in
`ensures`.

If the function has `emits` clauses, a call that does not revert must also emit the events they list, in
order, and no other one: `ensures` is then followed by `Emitted` (`Ratsol.Spec.Emit`), about the log the
call leaves. Without such a clause, the statement does not mention the log.

The arguments range over the values of their types, encoded as the ABI encodes them: a call to a
function with other calldata (dirty upper bits, too short) is not covered, nor is one with an unknown
selector if the contract has no `fallback`. The storage, the
caller and `msg.value` are arbitrary. If the contract has a mapping, the statement assumes
`MappingSlotsInjective n` for its `n` slots (`Ratsol.Layout.Mapping`), and if one is to a struct of more
than one slot, `MemberSlotsInjective n w` (`Ratsol.Layout.MemberSlot`). If the specification of `f`
reads entries `m[a][b]` of a mapping inside a mapping, the statement also assumes, before everything
else about the call, that their slots do not collide: `slots` (`Ratsol.Spec.Nested`), one property for
each entry it names and each two of them, read in `σ`.

`receive` and `fallback` have no selector. The statement of `receive` is about a call with empty
calldata. That of `fallback` is about a call with any calldata that nothing else handles (`Unmatched`):
it starts with none of the selectors, as when it has fewer than 4 bytes, and is not empty if the
contract has `receive`. Such a call is `callWith code σ caller value calldata`:

```
∀ σ caller value, requires → ∀ calldata, calldata.size < 2 ^ 256 → Unmatched selectors receive calldata →
  let r := callWith code σ caller value calldata
  (reverts_if → r reverts) ∧ (¬ reverts_if → ∃ σ', r ends normally with storage σ' ∧ ensures)
```

The call runs `callDispatcher` with fuel 100 on a single account holding the code and the storage
(`Ratsol.Yul.Harness.txStateWith`).

## The contract's address and its immutables

A call also depends on where the contract is deployed and on the values its constructor gave its
immutables. If the contract's code or the specification reads `address(this)`
(`Interface.ownAddress`), the statement is about every address: `∀ self` comes before `σ`. If the
contract has immutables, it is about any values of them, `∀ immutables`, also before `σ`: the word the
code has for each, by name. An immutable never changes, so a specification reads the same value before
and after the call. What the constructor makes true of the values (`fee <= 100`, `__self ==
address(this)`) is not assumed: a specification says it as an invariant, which the deployment has to
establish. Without them, the contract is at `contractAddr` and nothing is quantified.

## Invariants and ghost variables

A specification with invariants (`I`, all of them together) and ghost variables changes each
function's statement in three ways. The ghost variables' values before the call, `g₁ … gₖ`, are
integers like the arguments, quantified after `msg.value`; the invariant is assumed before the
call, read in `σ` with those values; and a call that does not revert must also re-establish it, read
in `σ'` with the ghost variables' values after the call (what the function's `update`s say):

```
∀ σ caller value, ∀ g₁ … gₖ, ∀ x₁ < bound T₁, ..., ∀ xₙ < bound Tₙ,
  I(σ, g) → requires →
  (reverts_if → r reverts) ∧
  (¬ reverts_if → ∃ σ', r ends normally with storage σ' ∧ ensures ∧ I(σ', g'))
```

Without invariants or ghost variables, this is the statement above. The functions' statements
alone say that every call keeps the invariant; that a deployment establishes it is a separate
theorem, about the creation code (`Checked.initStatement`). Together they say that the invariant
holds after the deployment and after every call that follows, as far as the calls are the ones
specified (well-encoded, to a specified function): what the functions' statements assume about the
state before a call is then true.
-/

namespace Ratsol.Spec

open EvmYul EvmYul.Yul Ratsol.Abi Ratsol.Yul Ratsol.Layout

/-- The outcome of `caller` calling the function with selector `sel` with the argument words `args`
and `value` wei, on the contract with runtime code `code` and storage `σ`, at the address `self` and
with the values `immutables` for its immutables. -/
def call (code : Ast.YulContract) (σ : Storage) (caller : AccountAddress) (value : UInt256) (sel : Nat)
    (args : List Nat) (self : AccountAddress := contractAddr) (immutables : Storage := ∅) :
    Except Yul.Exception (Yul.State × List Literal) :=
  callDispatcher 100 .none (txStateWith code σ caller value (calldataOf sel args) self immutables)

/-- `∀ self, k self` if `any`, and otherwise `k` of the address `contractAddr`. -/
def forallSelf (any : Bool) (k : AccountAddress → Prop) : Prop :=
  match any with
  | true => ∀ self : AccountAddress, k self
  | false => k contractAddr

/-- `∀ immutables, k immutables` if `any`, and otherwise `k` of no values. -/
def forallImmutables (any : Bool) (k : Storage → Prop) : Prop :=
  match any with
  | true => ∀ immutables : Storage, k immutables
  | false => k ∅

/-- The outcome of `caller` calling the contract with runtime code `code` and storage `σ` with
`calldata`, as it is, and `value` wei, at the address `self` and with the values `immutables` for its
immutables. -/
def callWith (code : Ast.YulContract) (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (calldata : ByteArray) (self : AccountAddress := contractAddr) (immutables : Storage := ∅) :
    Except Yul.Exception (Yul.State × List Literal) :=
  callDispatcher 100 .none (txStateWith code σ caller value calldata self immutables)

/-- `calldata` runs `fallback` in a contract with the given `selectors`: it does not start with one of
them and, if the contract has `receive`, is not empty. -/
def Unmatched (selectors : List Nat) (hasReceive : Bool) (calldata : ByteArray) : Prop :=
  (hasReceive = true → calldata.size ≠ 0) ∧ (4 ≤ calldata.size → selectorOf calldata ∉ selectors)

instance (selectors : List Nat) (hasReceive : Bool) (calldata : ByteArray) :
    Decidable (Unmatched selectors hasReceive calldata) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `k r` for the outcome `r` of every call that reaches a function by `e`, with the argument words
`args` for one with a selector, on a contract at the address `self` with the values `immutables` for its
immutables. -/
def Entry.forallCalls (e : Entry) (code : Ast.YulContract) (σ : Storage) (caller : AccountAddress)
    (value : UInt256) (args : List Nat) (self : AccountAddress) (immutables : Storage)
    (k : Except Yul.Exception (Yul.State × List Literal) → Prop) : Prop :=
  match e with
  | .selector n => k (call code σ caller value n args self immutables)
  | .receive => k (callWith code σ caller value .empty self immutables)
  | .fallback selectors hasReceive => ∀ calldata : ByteArray, calldata.size < 2 ^ 256 →
      Unmatched selectors hasReceive calldata → k (callWith code σ caller value calldata self immutables)

/-- `∀ x₁ < bound T₁, ..., ∀ xₙ < bound Tₙ, k [x₁, ..., xₙ]`. -/
def forallArgs : List SolType → (List Nat → Prop) → Prop
  | [], k => k []
  | t :: ts, k => ∀ x : Nat, x < t.bound → forallArgs ts fun xs => k (x :: xs)

/-- `∀ g₁ … gₙ : Int, k [g₁, …, gₙ]`: the values of `n` ghost variables. -/
def forallGhosts : Nat → (List Int → Prop) → Prop
  | 0, k => k []
  | n + 1, k => ∀ g : Int, forallGhosts n fun gs => k (g :: gs)

/-- `q ∧ p`, or just `q` when `p` is `true` (no invariant). -/
def andAlso (q : Prop) (p : Formula) (env : Env) : Prop :=
  match p with
  | .tt => q
  | p => q ∧ p.holds env

/-- `p → q`, or just `q` when `p` is `true` (no `requires`). -/
def assuming (p : Formula) (env : Env) (q : Prop) : Prop :=
  match p with
  | .tt => q
  | p => p.holds env → q

/-- `∃ x₁ < bound T₁, ..., ∃ xₙ < bound Tₙ, k [x₁, ..., xₙ]`. -/
def existsResults : List SolType → (List Nat → Prop) → Prop
  | [], k => k []
  | t :: ts, k => ∃ res : Nat, res < t.bound ∧ existsResults ts fun rs => k (res :: rs)

/-- The return data that consists of the given words, of 32 bytes each. -/
def wordBytes : List Nat → ByteArray
  | [] => .empty
  | [w] => (UInt256.ofNat w).toByteArray
  | w :: w' :: ws => (UInt256.ofNat w).toByteArray ++ wordBytes (w' :: ws)

/-- What a call that does not revert must do: end normally with some storage `σ'` and, for a function
that returns values, return the encoding, 32 bytes each, of some values `rs` of the types `returns`;
then `post σ' rs` (`rs` is empty for a function that returns nothing). -/
def Succeeds (returns : List SolType) (r : Except Yul.Exception (Yul.State × List Literal))
    (post : Storage → List Nat → Prop) (self : AccountAddress := contractAddr) : Prop :=
  ∃ σ', storageAfter r self = some σ' ∧
    match returns with
    | [] => post σ' []
    | ts => existsResults ts fun rs =>
        returnData r = some (wordBytes (encodeArgs ts rs)) ∧ post σ' rs

/-- The theorem that `code` meets the specification `f`, for a specification with the invariant
`inv` and `ghosts` ghost variables, and a contract at the address `self` with the values `immutables`
for its immutables, without the keccak256 hypothesis on the contract's mappings. -/
def FunSpec.statement (code : Ast.YulContract) (inv : Formula) (ghosts : Nat) (f : FunSpec)
    (self : AccountAddress := contractAddr) (immutables : Storage := ∅) : Prop :=
  ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256),
    forallGhosts ghosts fun gs =>
    forallArgs (f.params.map (·.type)) fun args =>
      let env : Env := ⟨σ, σ, caller, value, args, [], [], gs, self, immutables⟩
      assuming f.slots env <|
      assuming inv env <|
      assuming f.requires env <|
        f.entry.forallCalls code σ caller value (encodeArgs (f.params.map (·.type)) args) self immutables fun r =>
        (f.revertsIf.holds env → callReverted r = true) ∧
        (¬ f.revertsIf.holds env →
          Succeeds f.returns r (self := self) fun σ' rs =>
            let env' := { env with post := σ', results := rs }
            andAlso (andEmitted (f.ensures.holds env') f.emits env' (logsAfter r)) inv { env' with ghosts := f.updates.map (·.eval env') })

/-- The signature of a specified function, `f(T1,T2)`. -/
def FunSpec.signature (f : FunSpec) : String :=
  f.written.getD (Ratsol.Abi.signature f.name (f.params.map (·.type)))

/-- The theorem that `code` meets the specification of `f`, wherever the contract is deployed and
whatever its immutables are, without the keccak256 hypothesis. -/
def Checked.statementAnywhere (c : Checked) (code : Ast.YulContract) (f : FunSpec) : Prop :=
  forallSelf c.ownAddress fun self =>
    forallImmutables c.hasImmutables fun immutables =>
      f.statement code c.invariant c.ghosts.length self immutables

/-- `s` under the hypothesis on the slots of the members of structs in mappings, for a contract with `n`
static slots, if the theorems have one. -/
def Checked.assumingMembers (c : Checked) (n : Nat) (s : Prop) : Prop :=
  match c.membersHyp with
  | none => s
  | some w => MemberSlotsInjective n w → s

/-- The theorem that `code` meets the specification of `f`, under the specification's keccak256
hypotheses. -/
def Checked.statement (c : Checked) (code : Ast.YulContract) (f : FunSpec) : Prop :=
  match c.slotsHyp with
  | none => c.statementAnywhere code f
  | some n => MappingSlotsInjective n → c.assumingMembers n (c.statementAnywhere code f)

/-- The theorem that a deployment establishes the invariant: for any caller, value and constructor
arguments of the types `params`, a deployment `deploy caller value words`, for the ABI words of the
arguments, that ends normally leaves a storage in which the invariant holds, with the ghost
variables at their values at deployment and the immutables at the values the constructor set
(`immutablesAfter`). `self` is the address `deploy` deploys to. Under the specification's keccak256
hypotheses. A deployment that reverts establishes nothing and needs nothing. -/
def Checked.initStatement (c : Checked) (params : List SolType)
    (deploy : AccountAddress → UInt256 → List Nat → Except Yul.Exception (Yul.State × List Literal))
    (self : AccountAddress := contractAddr) : Prop :=
  let s := ∀ (caller : AccountAddress) (value : UInt256),
    forallArgs params fun args =>
      ∀ σ, storageAfter (deploy caller value (encodeArgs params args)) self = some σ →
        c.invariant.holds ⟨σ, σ, caller, value, args, [], [], c.ghosts.map fun g => (g.2 : Int),
          self, immutablesAfter (deploy caller value (encodeArgs params args))⟩
  match c.slotsHyp with
  | none => s
  | some n => MappingSlotsInjective n → c.assumingMembers n s

/-- The theorems a specification asks for, one per specified function, with its signature. -/
def Checked.theorems (c : Checked) (code : Ast.YulContract) : List (String × Prop) :=
  c.functions.map fun f => (f.signature, c.statement code f)

/-- The theorems that `code`, with interface `i`, meets the specification written in `text`: one per
specified function, in the order written. -/
def translate (i : Interface) (code : Ast.YulContract) (text : String) :
    Except String (List (String × Prop)) :=
  (checkText i text).map (·.theorems code)

/-- `code` meets the specification written in `text`: it is a valid specification for the interface
`i`, and every theorem it asks for holds.

Irreducible: unfolding it means evaluating `translate` on the text, which the elaborator cannot do
(it reaches its recursion limit as soon as it tries, for instance when a theorem of this type is used
as a term). Proofs unfold it explicitly (`unfold Meets`, `Ratsol.Spec.meets_of_checkText`); the
kernel is not affected. -/
@[irreducible] def Meets (i : Interface) (code : Ast.YulContract) (text : String) : Prop :=
  match translate i code text with
  | .ok ts => ∀ t ∈ ts, t.2
  | .error _ => False

/-- A deployment establishes the invariant of the specification written in `text`, for a contract
with interface `i` and constructor parameters of the types `params`, which `deploy` deploys to the
address `self` (`Checked.initStatement`). -/
@[irreducible] def Establishes (i : Interface) (params : List SolType)
    (deploy : AccountAddress → UInt256 → List Nat → Except Yul.Exception (Yul.State × List Literal))
    (text : String) (self : AccountAddress := contractAddr) : Prop :=
  match checkText i text with
  | .ok c => c.initStatement params deploy self
  | .error _ => False

/-- The hash that names the specification in a report: SHA-256 of the bytes of `text`, in
hexadecimal. -/
def specHash (text : String) : String := Sha256.hashHex text.toUTF8

end Ratsol.Spec
