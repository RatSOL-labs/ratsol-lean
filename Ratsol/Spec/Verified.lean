import Ratsol.Spec.Statement
import Ratsol.Yul.Lower

/-!
# What `ratsol verify` proves

`Verified i yul spec`: the parser reads `yul`, `solc`'s `irOptimized` output for a contract, as
some runtime code (`Ratsol.Yul.readRuntime`), and that code meets the specification written in
`spec` for a contract with interface `i` (`Meets`).

Both texts appear in the statement exactly as `ratsol verify` received them, so a proof of it is a
proof about those texts: the contract's runtime code is not given separately, and nothing computed
from the texts outside the kernel is taken on trust. What remains outside the statement is the
interface `i` (the contract's name, state variables and selectors), which is read from `solc`'s
output and cross-checked with it (`Ratsol.Solc.CrossCheck`).
-/

namespace Ratsol.Spec

open EvmYul.Yul

/-- The runtime code in the Yul text `yul` meets the specification written in `spec`. -/
def Verified (i : Interface) (yul spec : String) : Prop :=
  ∃ code, Ratsol.Yul.readRuntime yul = .ok code ∧ Meets i code spec

/-- `Verified` from the code the parser reads and a proof that this code meets the specification. -/
theorem verified_of_meets {i : Interface} {yul spec : String} {code : Ast.YulContract}
    (hread : Ratsol.Yul.readRuntime yul = .ok code) (h : Meets i code spec) :
    Verified i yul spec :=
  ⟨code, hread, h⟩

end Ratsol.Spec
