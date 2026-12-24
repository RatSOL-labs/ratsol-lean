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

If `vc_meets` leaves goals open, `contractMeets` fails and is admitted, so `contractVerified`
depends on `sorryAx`: the file still reports every function and the axioms.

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

/-- The namespace of the generated declarations. -/
def generatedNamespace : String := "RatsolVerify"

/-- The full name of the theorem the file proves. -/
def theoremName : String := generatedNamespace ++ ".contractVerified"

/-- The statement of that theorem, for the report. -/
def theoremStatement : String := "Ratsol.Spec.Verified contractInterface contractYul contractSpec"

/-- A state variable as a Lean term, on one line: a field of a structure instance that went on
    to the next line left of the first field would not parse, as `repr` may print a nested
    mapping's type. -/
def declTerm (d : Ratsol.Layout.Decl) : String := (repr d).pretty (width := 1000000)

/-- The interface as a Lean term. -/
def interfaceTerm (i : Interface) : String :=
  let vars := ", ".intercalate (i.vars.map declTerm)
  let sels := ", ".intercalate (i.selectors.map fun (sig, n) => s!"({sig.quote}, {n})")
  s!"\{ contract := {i.contract.quote}, vars := [{vars}], selectors := [{sels}] }"

/-- The Lean file for `p`, with `maxHeartbeats` for the proof by `vc_meets`. -/
def source (p : Prepared) (maxHeartbeats : Nat) : String :=
  s!"import Ratsol.Spec.Verified
import Ratsol.Yul.Elab
import Ratsol.Tactic.KernelRfl
import Ratsol.VC.Meets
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

/-- The contract's name, state variables and selectors, read from solc's output. -/
def contractInterface : Interface :=
  {interfaceTerm p.iface}

/-- The runtime code the parser reads from the Yul. -/
def contractCode : EvmYul.Yul.Ast.YulContract := yul_runtime% contractYul

theorem contractCode_read : Ratsol.Yul.readRuntime contractYul = .ok contractCode := by
  kernel_rfl

set_option maxHeartbeats {maxHeartbeats} in
set_option ratsol.vc.jsonReport true in
set_option ratsol.vc.solver true in
set_option Elab.async false in
theorem contractMeets : Meets contractInterface contractCode contractSpec := by
  vc_meets

theorem contractVerified : Verified contractInterface contractYul contractSpec :=
  verified_of_meets contractCode_read contractMeets

#report_axioms contractVerified

end {generatedNamespace}
"

end Ratsol.Verify
