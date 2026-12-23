import Ratsol.Yul.Exec
import Ratsol.Yul.Deploy
import Ratsol.Yul.CodeCopy

/-!
# `deploy_exec`: running creation code symbolically

`deploy_exec [extra lemmas]` is `yul_exec` with the builtins only creation code uses unfolded:
`datasize` and `dataoffset` look the name up in the execution environment's data objects
(`dataObjectOp`, `List.find?`), `codesize` is the size of its code bytes, and `codecopy` and
`datacopy` write them to memory (`yulCodeCopy`). Pass the size of the creation bytecode as an extra
lemma, so `codesize` and the copies get numbers. What it leaves is memory built from the code's
bytes, which the lemmas of `Ratsol.Yul.CodeCopy` take apart.
-/

namespace Ratsol.Yul

/-- `yul_exec` for creation code (see the module docstring). -/
syntax "deploy_exec" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

macro_rules
  | `(tactic| deploy_exec [$extra,*]) => `(tactic|
      yul_exec [$extra,*, EvmYul.Yul.dataObjectOp, EvmYul.Yul.ternaryCopyOp,
        EvmYul.SharedState.yulCodeCopy, List.find?, ByteArray.size_append, Ratsol.Yul.size_toByteArray])

end Ratsol.Yul
