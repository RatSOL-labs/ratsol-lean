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
  let r := call code σ caller value sel [x₁, ..., xₙ]
  (reverts_if → r reverts) ∧
  (¬ reverts_if → ∃ σ', r ends normally with storage σ' ∧ ensures)
```

where `requires` and `reverts_if` are read in the storage `σ` before the call, and `ensures` in `σ'`
(and `σ` under `old`). So the call reverts exactly when `reverts_if` holds: a function that always
reverts fails the second part, one that never does fails the first. A call that does not revert must
end normally (with `stop`, `return` or the end of the code), not with another exception or by running
out of fuel. For a function that returns a value of type `T`, it must also return one word, the ABI
encoding of some `res < bound T`, and `result` in `ensures` is `res`.

The arguments range over the values of their types, encoded as the ABI encodes them: a call with
other calldata (dirty upper bits, too short, an unknown selector) is not covered. The storage, the
caller and `msg.value` are arbitrary. If the contract has a mapping, the statement assumes
`MappingSlotsInjective n` for its `n` slots (`Ratsol.Layout.Mapping`).

The call runs `callDispatcher` with fuel 100 on a single account holding the code and the storage
(`Ratsol.Yul.Harness.txStateWith`).
-/

namespace Ratsol.Spec

open EvmYul EvmYul.Yul Ratsol.Abi Ratsol.Yul Ratsol.Layout

/-- The outcome of `caller` calling the function with selector `sel` with arguments `args` and
`value` wei, on the contract with runtime code `code` and storage `σ`. -/
def call (code : Ast.YulContract) (σ : Storage) (caller : AccountAddress) (value : UInt256) (sel : Nat)
    (args : List Nat) : Except Yul.Exception (Yul.State × List Literal) :=
  callDispatcher 100 .none (txStateWith code σ caller value (calldataOf sel args))

/-- `∀ x₁ < bound T₁, ..., ∀ xₙ < bound Tₙ, k [x₁, ..., xₙ]`. -/
def forallArgs : List SolType → (List Nat → Prop) → Prop
  | [], k => k []
  | t :: ts, k => ∀ x : Nat, x < t.bound → forallArgs ts fun xs => k (x :: xs)

/-- `p → q`, or just `q` when `p` is `true` (no `requires`). -/
def assuming (p : Formula) (env : Env) (q : Prop) : Prop :=
  match p with
  | .tt => q
  | p => p.holds env → q

/-- What a call that does not revert must do: end normally with some storage `σ'` and, for a function
that returns a value of type `T`, return the 32-byte encoding of some `res < bound T`; then
`post σ' res` (`res` is 0 for a function that returns nothing). -/
def Succeeds (returns : Option SolType) (r : Except Yul.Exception (Yul.State × List Literal))
    (post : Storage → Nat → Prop) : Prop :=
  ∃ σ', storageAfter r = some σ' ∧
    match returns with
    | none => post σ' 0
    | some t => ∃ res, res < t.bound ∧ returnData r = some (UInt256.ofNat res).toByteArray ∧ post σ' res

/-- The theorem that `code` meets the specification `f`, without the keccak256 hypothesis. -/
def FunSpec.statement (code : Ast.YulContract) (f : FunSpec) : Prop :=
  ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256),
    forallArgs (f.params.map (·.type)) fun args =>
      let env : Env := ⟨σ, σ, caller, value, args, [], 0, []⟩
      assuming f.requires env <|
        let r := call code σ caller value f.selector args
        (f.revertsIf.holds env → callReverted r = true) ∧
        (¬ f.revertsIf.holds env →
          Succeeds f.returns r fun σ' res => f.ensures.holds { env with post := σ', result := res })

/-- The signature of a specified function, `f(T1,T2)`. -/
def FunSpec.signature (f : FunSpec) : String := Ratsol.Abi.signature f.name (f.params.map (·.type))

/-- The theorem that `code` meets the specification of `f`, under the specification's keccak256
hypothesis. -/
def Checked.statement (c : Checked) (code : Ast.YulContract) (f : FunSpec) : Prop :=
  match c.slotsHyp with
  | none => f.statement code
  | some n => MappingSlotsInjective n → f.statement code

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

/-- The hash that names the specification in a report: SHA-256 of the bytes of `text`, in
hexadecimal. -/
def specHash (text : String) : String := Sha256.hashHex text.toUTF8

end Ratsol.Spec
