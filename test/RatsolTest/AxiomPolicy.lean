import Ratsol.Axioms
import Std.Tactic.BVDecide

/-!
# Tests for the axiom policy checker

`#assert_proved` must accept a proof that uses standard axioms only, and reject a proof that uses
`sorry` or native evaluation. `#report_axioms` must report the axioms of each, as JSON, without
judging them. `#guard_msgs` fails the build if the messages differ from the expected ones.
-/

namespace RatsolTest.AxiomPolicy

theorem viaKernel : 2 + 2 = 4 := by decide

/-- info: RatsolTest.AxiomPolicy.viaKernel: PROVED (axioms: []) -/
#guard_msgs in
#assert_proved viaKernel

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem viaSorry : 2 + 2 = 4 := by sorry

/-- error: RatsolTest.AxiomPolicy.viaSorry: not PROVED, depends on disallowed axioms [sorryAx] -/
#guard_msgs in
#assert_proved viaSorry

-- `native_decide` adds an auxiliary axiom for each use that asserts the compiled evaluation's result.
theorem viaNative : 2 + 2 = 4 := by native_decide

/-- error: RatsolTest.AxiomPolicy.viaNative: not PROVED, depends on disallowed axioms [RatsolTest.AxiomPolicy.viaNative._native.native_decide.ax_1_1] -/
#guard_msgs in
#assert_proved viaNative

-- `bv_decide` checks the SAT solver's certificate by native evaluation and records it the same way.
theorem viaBvDecide (x y : BitVec 16) : (x ^^^ y) + 2 * (x &&& y) = x + y := by bv_decide

/-- error: RatsolTest.AxiomPolicy.viaBvDecide: not PROVED, depends on disallowed axioms [RatsolTest.AxiomPolicy.viaBvDecide._native.bv_decide.ax_1_5] -/
#guard_msgs in
#assert_proved viaBvDecide

/-- info: {"axioms":[],"ratsol":"axioms","theorem":"RatsolTest.AxiomPolicy.viaKernel"} -/
#guard_msgs in
#report_axioms viaKernel

/-- info: {"axioms":["sorryAx"],"ratsol":"axioms","theorem":"RatsolTest.AxiomPolicy.viaSorry"} -/
#guard_msgs in
#report_axioms viaSorry

/--
info: {"axioms":["RatsolTest.AxiomPolicy.viaNative._native.native_decide.ax_1_1"],"ratsol":"axioms","theorem":"RatsolTest.AxiomPolicy.viaNative"}
-/
#guard_msgs in
#report_axioms viaNative

end RatsolTest.AxiomPolicy
