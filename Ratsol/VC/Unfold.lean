import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# `vc_unfold`: the definitions a statement about a call is written in

A theorem about a call is usually written with a few definitions of its own: the slot of a balance
(`balSlot a`), the balance read from storage (`balanceOf σ a`), a selector. `vc_prove` unfolds every
definition tagged `@[vc_unfold]` before it runs the call, so a theorem is proved by `vc_prove` alone,
and the definitions an example uses are tagged once, where they are defined.
-/

/-- Definitions that `vc_prove` unfolds in a statement before it runs the call. -/
register_simp_attr vc_unfold
