import Ratsol.Tactic.KernelRfl

/-!
# `kernel_rfl` tests

A false claim, such as `example : (List.range 100).sum = 4951 := by kernel_rfl`, fails with
`(kernel) declaration type mismatch` when the declaration is added; that is the point of the tactic,
and it cannot be written as a passing test here.
-/

namespace RatsolTest.Tactic

theorem rangeSum : (List.range 100).sum = 4950 := by kernel_rfl

theorem stringJoin : String.join ["Yu", "l"] = "Yul" := by kernel_rfl

end RatsolTest.Tactic
