import Ratsol.Spec.Lemmas
import Ratsol.Yul.Deploy

/-!
# A deployment of what `solc` compiled

`deployment yul creation runtime` is the deployment of a contract, for any contract, from `solc`'s
output alone: `yul` is its `irOptimized` text, and `creation` and `runtime` are its creation and
runtime bytecode from the same compilation. The creation code is the one `readCreation` reads from
the text, the data objects are the ones `solcObjects` takes from the bytecode, and the code sees the
creation bytecode followed by the ABI encoding of the arguments. It is an error if the text or the
bytecode cannot be read.

`DeploymentEstablishes` is the theorem a specification with an invariant asks for about that
deployment. `Establishes` alone is not enough: it speaks only of deployments that end with some
storage, so it holds of one that never does, such as one that runs out of fuel. That would say
nothing about the EVM, where the same deployment may well end. So the statement also asks that every
deployment ends normally or reverts (`EndsOrReverts`), whatever the caller, the value and the
arguments. For the same reason it asks that the parameters' types are value types: a mapping is not
the type of an argument, so a statement about every argument of that type would hold of anything.

What the statement does not say:

- that the deployed code is `runtime`: it is about the storage only;
- that some deployment succeeds: a constructor that always reverts establishes any invariant;
- that the calls that follow run with the immutables the constructor set: the functions' theorems hold
  for any values of them, and assume of them only the invariant, which holds of the values it set;
- that `params` are the constructor's parameters. They are part of the statement, as the interface is;
  `Ratsol.Solc.readConstructorParams` reads them from the AST of the same compilation. The arguments
  range over the values of these types, encoded as the ABI encodes them.
-/

namespace Ratsol.Spec

open EvmYul EvmYul.Yul Ratsol.Abi Ratsol.Yul

/-- The deployment of the contract with `irOptimized` text `yul`, creation bytecode `creation` and
runtime bytecode `runtime` to the address `self`: its outcome for a caller, a value and the ABI words
of the constructor arguments, run with fuel 100 as calls are (`Ratsol.Spec.call`). -/
def deployment (yul : String) (creation runtime : ByteArray) (self : AccountAddress := contractAddr) :
    Except String (AccountAddress → UInt256 → List Nat → Outcome) := do
  let code ← readCreation yul
  let objects ← solcObjects yul creation runtime
  return fun caller value args =>
    callDispatcher 100 .none
      (deployStateWith code (creation ++ abiWords args) objects caller value self)

/-- `deployment` from the creation code and the data objects read separately. -/
theorem deployment_eq {yul : String} {creation runtime : ByteArray} {code : Ast.YulContract}
    {objects : List DataObject} {self : AccountAddress} (hcode : readCreation yul = .ok code)
    (hobjects : solcObjects yul creation runtime = .ok objects) :
    deployment yul creation runtime self = .ok fun caller value args =>
      callDispatcher 100 .none
        (deployStateWith code (creation ++ abiWords args) objects caller value self) := by
  unfold deployment
  rw [hcode, hobjects]
  rfl

/-- Every deployment with constructor arguments of the types `params` ends normally, with some
storage, or reverts: none runs out of fuel or stops with another exception. -/
def EndsOrReverts (params : List SolType)
    (deploy : AccountAddress → UInt256 → List Nat → Outcome)
    (self : AccountAddress := contractAddr) : Prop :=
  ∀ (caller : AccountAddress) (value : UInt256),
    forallArgs params fun args =>
      let r := deploy caller value (encodeArgs params args)
      callReverted r = true ∨ ∃ σ, storageAfter r self = some σ

/-- The deployment of the contract `solc` compiled to `yul`, `creation` and `runtime` establishes the
invariant of the specification written in `text`, for a contract with interface `i` and constructor
parameters of the types `params`: these are value types of the supported subset, every deployment
ends normally or reverts, and one that ends normally leaves a storage in which the invariant holds
(`Establishes`), at any address if the code or the specification reads it (`Interface.ownAddress`).
False if the output or the specification cannot be read. -/
@[irreducible] def DeploymentEstablishes (i : Interface) (params : List SolType) (yul : String)
    (creation runtime : ByteArray) (text : String) : Prop :=
  forallSelf i.ownAddress fun self =>
    match deployment yul creation runtime self with
    | .ok deploy => (∀ t ∈ params, t.IsValue ∧ t.WellFormed) ∧ EndsOrReverts params deploy self ∧
        Establishes i params deploy text self
    | .error _ => False

/-- `DeploymentEstablishes`, for the deployment `deploy` that the output gives and a contract whose
address nothing reads. -/
theorem deploymentEstablishes_iff {i : Interface} {params : List SolType} {yul : String}
    {creation runtime : ByteArray} {text : String}
    {deploy : AccountAddress → UInt256 → List Nat → Outcome}
    (h : deployment yul creation runtime = .ok deploy) (hself : i.ownAddress = false := by rfl) :
    DeploymentEstablishes i params yul creation runtime text ↔
      (∀ t ∈ params, t.IsValue ∧ t.WellFormed) ∧ EndsOrReverts params deploy ∧
        Establishes i params deploy text := by
  unfold DeploymentEstablishes
  rw [hself]
  unfold forallSelf
  dsimp only
  rw [h]

/-- `forallSelf` of what holds of every address. -/
theorem forallSelf_of_forall {any : Bool} {k : AccountAddress → Prop} (h : ∀ self, k self) :
    forallSelf any k := by
  cases any
  · exact h _
  · exact h

/-- A consequence of two statements about the address, for each address they are about. -/
theorem forallSelf_mono₂ {any : Bool} {p q k : AccountAddress → Prop}
    (h : ∀ self, p self → q self → k self) (hp : forallSelf any p) (hq : forallSelf any q) :
    forallSelf any k := by
  cases any
  · exact h _ hp hq
  · exact fun self => h self (hp self) (hq self)

/-- `DeploymentEstablishes` from the creation code and the data objects read separately, and a proof
of each of its parts about the deployment they give. -/
theorem deploymentEstablishes_of {i : Interface} {params : List SolType} {yul : String}
    {creation runtime : ByteArray} {text : String} {code : Ast.YulContract}
    {objects : List DataObject} (hcode : readCreation yul = .ok code)
    (hobjects : solcObjects yul creation runtime = .ok objects)
    (hparams : ∀ t ∈ params, t.IsValue ∧ t.WellFormed)
    (hends : forallSelf i.ownAddress fun self => EndsOrReverts params (fun caller value args =>
      callDispatcher 100 .none
        (deployStateWith code (creation ++ abiWords args) objects caller value self)) self)
    (hestablishes : forallSelf i.ownAddress fun self => Establishes i params (fun caller value args =>
      callDispatcher 100 .none
        (deployStateWith code (creation ++ abiWords args) objects caller value self)) text self) :
    DeploymentEstablishes i params yul creation runtime text := by
  unfold DeploymentEstablishes
  refine forallSelf_mono₂ (fun self he hs => ?_) hends hestablishes
  rw [deployment_eq hcode hobjects]
  exact ⟨hparams, he, hs⟩

/-- Output that gives no deployment establishes nothing. -/
theorem not_deploymentEstablishes_of_error {i : Interface} {params : List SolType} {yul : String}
    {creation runtime : ByteArray} {text e : String}
    (h : ∀ self, deployment yul creation runtime self = .error e) :
    ¬ DeploymentEstablishes i params yul creation runtime text := by
  unfold DeploymentEstablishes
  simp only [h]
  cases i.ownAddress
  · exact id
  · exact fun hf => hf contractAddr

end Ratsol.Spec
