import Ratsol.Verify.Input

/-!
# The Lean file that states the verification

`source` writes the Lean file that `ratsol-core` asks Lean to check. The Yul text and the
specification are not copied into it: they are written to `Contract.yul` and `Contract.spec` next
to it, byte for byte as received, and read with `include_str`, so the theorem is about exactly the
bytes the report's hashes are computed from. The file states and proves:

- `contractCode`, the runtime code the parser reads from the Yul (`yul_runtime%`), and
  `contractCode_read`, the kernel's check that the parser reads the Yul as that code;
- `contractMeets`: the code meets the specification, by `vc_meets`, which also logs the result of
  each function as JSON (`ratsol.vc.jsonReport`) and tries to close the goals symbolic execution
  leaves open with an SMT solver whose proof is rebuilt in Lean (`ratsol.vc.solver`,
  `Ratsol.VC.Solver`). It is elaborated in order with the rest of the file (`Elab.async false`), so
  that `vc_meets` can run its own steps without the simp lemmas lean-smt brings;
- `contractVerified`: the Yul text meets the specification (`Ratsol.Spec.Verified`), and
  `#report_axioms` reports the axioms its proof depends on.

With an invariant, `contractVerified` says that the functions keep it, so the file also states and
proves (`deploymentSource`):

- `contractCreation` and `contractRuntime`, the creation and runtime bytecode, read from `solc`'s
  output, which is written to `Contract.json` as received (`solc_bytecode%`);
- `contractDeploys`: the deployment of this code establishes the invariant
  (`Ratsol.Spec.DeploymentEstablishes`), by `vc_deployment`, which logs its result as JSON too, and
  its axioms.

A constructor with a parameter outside the supported subset has no such statement: the file is then
the same as without an invariant.

If `vc_meets` leaves goals open, `contractMeets` fails and is admitted, so `contractVerified`
depends on `sorryAx`: the file still reports every function and the axioms. The same goes for
`vc_deployment` and `contractDeploys`.

`statementSource` writes a second file, with the same imports, the same definitions and the same
statements, and no proof. Lean checks it in a process that does not load the solver's library, and
`Ratsol.Verify.Recheck` compares what the first file proved with it.

Nothing from the input is written into the file except as string literals (`String.quote`): a
source unit's name, for instance, is chosen by whoever runs `solc`, and may contain the characters
that end a comment and let the rest of the name be read as Lean commands.
-/

namespace Ratsol.Verify

open Ratsol.Spec

/-- The name of the file with the Yul text, next to the Lean file. -/
def yulFile : String := "Contract.yul"

/-- The name of the file with the specification, next to the Lean file. -/
def specFile : String := "Contract.spec"

/-- The name of the file with `solc`'s output, next to the Lean file. -/
def outputFile : String := "Contract.json"

/-- The namespace of the generated declarations. -/
def generatedNamespace : String := "RatsolVerify"

/-- The full name of the theorem the file proves. -/
def theoremName : String := generatedNamespace ++ ".contractVerified"

/-- The statement of that theorem, for the report. -/
def theoremStatement : String := "Ratsol.Spec.Verified contractInterface contractYul contractSpec"

/-- The full name of the theorem about the deployment, for a specification with an invariant. -/
def deploymentName : String := generatedNamespace ++ ".contractDeploys"

/-- The constructor's parameter types as a Lean term, on one line (see `declTerm`). -/
def paramsTerm (params : List Ratsol.Abi.SolType) : String :=
  s!"[{", ".intercalate (params.map fun t => (repr t).pretty (width := 1000000))}]"

/-- The statement of the theorem about the deployment, for the report. -/
def deploymentStatement (params : List Ratsol.Abi.SolType) : String :=
  s!"Ratsol.Spec.DeploymentEstablishes contractInterface {paramsTerm params} contractYul \
    contractCreation contractRuntime contractSpec"

/-- The constructor's parameter types, if the file states the theorem about the deployment: the
    specification has an invariant and the types are in the supported subset. -/
def Prepared.deploymentParams? (p : Prepared) : Option (List Ratsol.Abi.SolType) :=
  if p.invariant then p.constructorParams.toOption else none

/-- A state variable as a Lean term, on one line: a field of a structure instance that went on
    to the next line left of the first field would not parse, as `repr` may print a nested
    mapping's type. -/
def declTerm (d : Ratsol.Layout.Decl) : String := (repr d).pretty (width := 1000000)

/-- An event as a Lean term. -/
def eventTerm (e : Ratsol.Abi.Event) : String := (repr e).pretty (width := 1000000)

/-- The interface as a Lean term. What it says besides the declarations in storage and the selectors is
    written only if there is something to say. -/
def interfaceTerm (i : Interface) : String :=
  let vars := ", ".intercalate (i.vars.map declTerm)
  let sels := ", ".intercalate (i.selectors.map fun (sig, n) => s!"({sig.quote}, {n})")
  let unselected := ", ".intercalate (i.unselected.map fun u => s!".{u.name}")
  let imms := ", ".intercalate (i.immutables.map fun m => (repr m).pretty (width := 1000000))
  let immutables := if i.immutables.isEmpty then "" else s!", immutables := [{imms}]"
  let events := if i.events.isEmpty then "" else
    s!", events := [{", ".intercalate (i.events.map eventTerm)}]"
  let ownAddress := if i.ownAddress then ", ownAddress := true" else ""
  let strs := ", ".intercalate (i.structs.map fun s => (repr s).pretty (width := 1000000))
  let structs := if i.structs.isEmpty then "" else s!", structs := [{strs}]"
  s!"\{ contract := {i.contract.quote}, vars := [{vars}], selectors := [{sels}], \
    unselected := [{unselected}]{immutables}{events}{ownAddress}{structs} }"

/-- How deep Lean may recurse in a proof. The default, 512, is not enough for the memory of a function
    that returns a struct of many members. It only limits the search for the proof. -/
def maxRecDepth : Nat := 4096

/-- What the theorem about the deployment of contract `name` is about. -/
def deploymentDefinitions (name : String) : String :=
  s!"
/-- solc's standard JSON output, as received. -/
def contractOutput : String := include_str {outputFile.quote}

/-- The creation bytecode in solc's output. -/
def contractCreation : ByteArray :=
  solc_bytecode% contractOutput {name.quote} \"bytecode\"

/-- The runtime bytecode in solc's output. -/
def contractRuntime : ByteArray :=
  solc_bytecode% contractOutput {name.quote} \"deployedBytecode\"
"

/-- The part of the Lean file about the deployment of contract `name`, whose constructor has
    parameters of the types `params`. -/
def deploymentSource (name : String) (params : List Ratsol.Abi.SolType) (maxHeartbeats : Nat) :
    String :=
  s!"{deploymentDefinitions name}
set_option maxHeartbeats {maxHeartbeats} in
set_option maxRecDepth {maxRecDepth} in
set_option ratsol.vc.jsonReport true in
set_option Elab.async false in
theorem contractDeploys :
    {deploymentStatement params} := by
  vc_deployment

#report_axioms contractDeploys
"

/-- The start of both Lean files for `p`: the imports, and what `contractVerified` is about. -/
def definitions (p : Prepared) : String :=
  s!"import Ratsol.Spec.Verified
import Ratsol.Spec.Deployment
import Ratsol.Yul.Elab
import Ratsol.Tactic.KernelRfl
import Ratsol.Solc.Bytecode
import Ratsol.VC.Meets
import Ratsol.VC.Deployment
import Ratsol.VC.Solver
import Ratsol.Axioms

/-!
Written by ratsol-core: the contract's Yul meets its specification.
-/

namespace {generatedNamespace}

open Ratsol.Spec

/-- solc's irOptimized output for the contract, as received. -/
def contractYul : String := include_str {yulFile.quote}

/-- The specification, as received. -/
def contractSpec : String := include_str {specFile.quote}

/-- The contract's name, state variables and selectors, which of `receive` and `fallback` it has, and what
    else the specification or the code depends on, read from solc's output. -/
def contractInterface : Interface :=
  {interfaceTerm p.iface}
"

/-- The Lean file for `p`, with `maxHeartbeats` for each proof, by `vc_meets` and, for a
    specification with an invariant, by `vc_deployment`. -/
def source (p : Prepared) (maxHeartbeats : Nat) : String :=
  let deployment := match p.deploymentParams? with
    | some params => deploymentSource p.name params maxHeartbeats
    | none => ""
  s!"{definitions p}
/-- The runtime code the parser reads from the Yul. -/
def contractCode : EvmYul.Yul.Ast.YulContract := yul_runtime% contractYul

theorem contractCode_read : Ratsol.Yul.readRuntime contractYul = .ok contractCode := by
  kernel_rfl

set_option maxHeartbeats {maxHeartbeats} in
set_option maxRecDepth {maxRecDepth} in
set_option ratsol.vc.jsonReport true in
set_option ratsol.vc.solver true in
set_option Elab.async false in
theorem contractMeets : Meets contractInterface contractCode contractSpec := by
  vc_meets

theorem contractVerified :
    {theoremStatement} :=
  verified_of_meets contractCode_read contractMeets

#report_axioms contractVerified
{deployment}
end {generatedNamespace}
"

/-- The Lean file with the statements of the theorems that `source p` proves, without the proofs. -/
def statementSource (p : Prepared) : String :=
  let deployment := match p.deploymentParams? with
    | some params => s!"{deploymentDefinitions p.name}
theorem contractDeploys :
    {deploymentStatement params} := sorry
"
    | none => ""
  s!"{definitions p}
theorem contractVerified :
    {theoremStatement} := sorry
{deployment}
end {generatedNamespace}
"

/-- The full names of the theorems that `source p` must prove. -/
def theoremNames (p : Prepared) : List String :=
  theoremName :: if p.deploymentParams?.isSome then [deploymentName] else []

end Ratsol.Verify
