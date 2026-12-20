import Lean.Elab.Tactic

/-!
# `kernel_rfl`: equality checked by the kernel alone

`kernel_rfl` closes a goal `a = b` with `Eq.refl a` without checking anything itself: the Lean
kernel checks that `a` and `b` are definitionally equal when the declaration is added, and rejects
the declaration if they are not.

This is for equalities that hold by evaluation, such as "the parser turns this text into this
AST". The elaborator's `rfl` gives up on them (its unfolding heuristics hit the recursion limit or
fail to see through literals), while the kernel evaluates both sides directly. The tactic adds no
axiom and is not trusted: a wrong claim fails with `(kernel) declaration type mismatch`.
-/

namespace Ratsol.Tactic

open Lean Elab Tactic Meta

/-- Closes `a = b` by `Eq.refl a`, leaving the check that both sides are definitionally equal to
    the kernel. -/
elab "kernel_rfl" : tactic => liftMetaTactic fun g => do
  let ty ← whnfR (← g.getType)
  let some (_, a, _) := ty.eq? | throwError "kernel_rfl: the goal is not an equality"
  g.assign (← mkEqRefl a)
  return []

end Ratsol.Tactic
