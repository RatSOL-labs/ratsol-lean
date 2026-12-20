import Ratsol.Yul.Lower
import Ratsol.Tactic.KernelRfl
import RatsolTest.Diff.ControlFlow
import RatsolTest.Diff.Functions
import RatsolTest.Diff.Arithmetic
import RatsolTest.Diff.Data

/-!
# The parser agrees with EVMYulLean's notation on the differential test programs

Each differential test case is written with `<yul ... >` and `<yulf ... >`, which keep the source
text and elaborate it with EVMYulLean's own Yul notation. Here `readContract` reads the same text
(the whole program, `DiffCase.yulText`, as `solc` compiles it in `difftest/`) and must give the same
contract: two independent translations from text to AST, compared by the kernel on all programs.
-/

namespace RatsolTest.Parser.DiffPrograms

open Ratsol.Yul RatsolTest.Diff

theorem controlFlowAgrees :
    ControlFlow.cases.map (readContract ·.yulText) = ControlFlow.cases.map (.ok ·.contract) := by
  kernel_rfl

theorem functionsAgree :
    Functions.cases.map (readContract ·.yulText) = Functions.cases.map (.ok ·.contract) := by
  kernel_rfl

theorem arithmeticAgrees :
    Arithmetic.cases.map (readContract ·.yulText) = Arithmetic.cases.map (.ok ·.contract) := by
  kernel_rfl

theorem dataAgrees : Data.cases.map (readContract ·.yulText) = Data.cases.map (.ok ·.contract) := by
  kernel_rfl

end RatsolTest.Parser.DiffPrograms
