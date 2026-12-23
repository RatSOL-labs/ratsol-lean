import Ratsol.VC.Unfold
import Ratsol.VC.Loop

/-!
# `vc_prove`: a theorem about a call, by symbolic execution

`vc_loop` needs the goal in a set form: the call unfolded down to the interpreter, the contract's code
as equations (`add_code_eqns`), and words as numbers. `vc_prove` brings a theorem written by hand
into that form and runs it, with nothing written for the theorem itself:

1. introduces what the statement binds, turns each word variable `x : UInt256` (such as
   `msg.value`) into `ofNat x` with `hx : x < 2 ^ 256`, as `vc_meets` does, and splits on each
   `Bool` variable (`vc_cases_bools`);
2. unfolds, in the goal and the hypotheses, the definitions tagged `@[vc_unfold]` (those the
   example writes its statements in), the outcomes of a call (`revertData`, `returnData`,
   `slotAfter`, `storageAfter`, `callReverted`), the call itself (`call`, `callDispatcher`,
   `txStateWith`) and packed fields (`Field.get`, `bits`, `Field.set`, `setBits`: arithmetic that
   `vc_omega` reads), and reads storage as `slotWord`, the form `vc_simp` leaves it in;
3. adds `b ≠ a` for each hypothesis `a ≠ b` (`vc_ne_symm`), the selector of symbolic calldata
   (`vc_calldata_selectors`), the code equations, and runs `vc_loop`.

What `vc_loop` cannot close is left open, without the code equations, so the proof fails with goals
that show only the path to them: the hypotheses and the branch conditions (`vc_0`, `vc_1`, …).
-/

namespace Ratsol.VC

open Lean Meta Elab Tactic

set_option hygiene false in
/-- Replaces each word variable `x : UInt256` of the context by `ofNat x`, with `hx : x < 2 ^ 256`
    (`x` becomes a number of the same name). -/
elab "vc_words_ofNat" : tactic => do
  let names ← withMainContext do
    let mut out := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if (← instantiateMVars d.type).isConstOf ``EvmYul.UInt256 then out := out.push d.userName
    return out
  for n in names do
    let x := mkIdent n
    -- the bound is named after the variable even when `intros` made the variable inaccessible
    let hx := mkIdent (Name.mkSimple s!"h{n.eraseMacroScopes}")
    evalTactic (← `(tactic| obtain ⟨$x:ident, $hx:ident, rfl⟩ := Ratsol.UInt256.exists_ofNat $x))

/-- Splits the goal on each `Bool` variable of the context, so that a `bool` argument
    (`calldataOf sel [f.toNat]`) is a number in each case: `omega` does not know that `f.toNat` is 0
    or 1. -/
elab "vc_cases_bools" : tactic => do
  let names ← withMainContext do
    let mut out := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if (← instantiateMVars d.type).isConstOf ``Bool then out := out.push d.userName
    return out
  for n in names do
    evalTactic (← `(tactic| all_goals cases $(mkIdent n):ident))

/-- Adds `b ≠ a` for each hypothesis `a ≠ b`. `vc_simp` rewrites with a hypothesis as it is
    written, and the code may compare the two the other way round (`eq(1, slot)` where the theorem
    assumes `slot ≠ 1`). -/
elab "vc_ne_symm" : tactic => liftMetaTactic fun g => g.withContext do
  let mut g := g
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some p := (← whnfR (← instantiateMVars d.type)).not? | continue
    let some (_, a, b) := p.eq? | continue
    let (_, g') ← (← g.assert (d.userName.appendAfter "_symm") (mkNot (← mkEq b a))
      (← mkAppM ``Ne.symm #[d.toExpr])).intro1P
    g := g'
  return [g]

/-- For each calldata `cd` of the context that has at least 4 bytes (by `omega`), adds that the
    selector the dispatcher reads is `selectorOf cd` (`selector_eq`), and `List.find?_cons`, so that
    `vc_loop` compares that selector with each case of the switch in turn. Calldata built from a
    selector (`calldataOf`) needs neither: `vc_simp` reads its selector as a number. -/
elab "vc_calldata_selectors" : tactic => do
  let names ← withMainContext do
    let mut out := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if (← instantiateMVars d.type).isConstOf ``ByteArray then out := out.push d.userName
    return out
  for n in names do
    let h := mkIdent (n.appendAfter "_selector")
    evalTactic (← `(tactic| try (
      have $h:ident := Ratsol.Abi.selector_eq $(mkIdent n) (by omega)
      have hfind_cons := @List.find?_cons.{0})))

/-- Proves a theorem about a call by symbolic execution (see the module docstring). -/
syntax "vc_prove" : tactic
macro_rules | `(tactic| vc_prove) => `(tactic| (
  intros
  vc_words_ofNat
  vc_cases_bools
  all_goals try simp (config := { zetaDelta := true, implicitDefEqProofs := false }) only [vc_unfold,
    Ratsol.Yul.revertData, Ratsol.Yul.returnData, Ratsol.Yul.slotAfter, Ratsol.Yul.storageAfter,
    Ratsol.Yul.callReverted, Ratsol.Spec.call, EvmYul.Yul.callDispatcher, Ratsol.Yul.txStateWith,
    Ratsol.Layout.Field.get, Ratsol.Layout.bits, Ratsol.Layout.Field.set, Ratsol.Layout.setBits,
    Ratsol.Spec.getD_find?_eq_slotWord,
    Ratsol.UInt256.toNat_ofNat, Nat.reducePow, Ratsol.VC.slotWord_mod, Bool.toNat_false,
    Bool.toNat_true] at *
  all_goals vc_ne_symm
  all_goals vc_calldata_selectors
  all_goals add_code_eqns
  all_goals vc_loop
  all_goals clear_code_eqns))

end Ratsol.VC
