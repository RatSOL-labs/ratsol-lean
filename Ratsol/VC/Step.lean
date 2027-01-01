import Ratsol.Yul.Exec
import Ratsol.Spec.Lemmas
import Ratsol.VC.Bitwise
import Ratsol.VC.Emit
import Ratsol.VC.Immutable
import Ratsol.VC.Mapping
import Ratsol.VC.Memory
import Ratsol.VC.MulDiv
import Ratsol.VC.Sqrt
import Ratsol.VC.Log2
import Ratsol.VC.Return
import Ratsol.VC.Revert
import Ratsol.VC.Signed
import Ratsol.VC.Switch

/-!
# One step of symbolic execution that stops at unknown branches

`yul_exec` runs a call to the end in one `simp`. On a symbolic state, every `if` whose condition
`simp` cannot decide doubles the term: `simp` goes on to execute both branches, and everything after
them twice. `vc_simp` is `yul_exec` (with the mapping lemmas) that stops there instead:

* `stopIte`, run before the subterms (`↓`): at an `if` on an execution outcome (`Except …` or a Yul
  `State`), it simplifies only the condition. If that gives `True` or `False` it takes the branch;
  otherwise it keeps the `if`, with the condition in simplified form, and does not enter either
  branch. The tactic that calls `vc_simp` then splits the goal on that condition.
* `pushMatch`, also before the subterms: at a `match` on an execution outcome whose discriminant
  executes to such an `if`, it stops too, so the code after the `if` is not run on an unknown state.

`vc_simp` also turns storage reads into `slotWord` and `solc`'s masks into arithmetic (`andMask`), so
the conditions it leaves are arithmetic that `vc_omega` can decide, and a word returned at `128`, or
at the free memory pointer read back with `mload(64)`, into the word itself (`return_word_at_128`,
`Ratsol.VC.Memory`), a word read anywhere else in memory into the one written there
(`Ratsol.Yul.WordAt`), the data of a return of several words into these words (`Ratsol.VC.Return`),
signed comparisons and sign extensions into the terms a specification has for
them (`Ratsol.VC.Signed`), and the data of `solc`'s `Panic` and `Error` reverts into bytes
(`Ratsol.VC.Revert`). An event (`log0` to `log4`) appends to a log that no opcode reads
(`Ratsol.VC.Event`), and that the `emits` clauses are compared with at the end (`Ratsol.VC.Emit`). An immutable is a word that only creation code sets (`Ratsol.VC.Immutable`). A `switch` on a variable is one `if` per case (`Ratsol.VC.Switch`). A
call of a proved `mulDiv` or `sqrt` becomes its result (`mulDivCall`, `sqrtCall`,
`Ratsol.VC.Library`), and the words that OpenZeppelin's `log2` computes become the logarithm
(`Ratsol.VC.Log2`). Its discharger, `vc_simp_disch`, also tries `vc_omega` with the context, so a
rewrite that needs a bound the context gives, such as `mod_addr_of_lt`, applies.

Proofs: `vc_simp` sets `implicitDefEqProofs := false`, so `simp` writes a proof step for every rewrite
by an `rfl` lemma too. Without it, `simp` replaces `(UInt256.ofNat x).toNat` by `x % 2 ^ 256`
(`Ratsol.UInt256.toNat_ofNat`) with no proof, the kernel has to see that the two are equal by
itself, and when `x` is a symbolic product such as `w * 2 ^ 160` it unfolds the multiplication one
successor at a time: the check of a proof that `simp` built in one second runs out of memory.

Matches: with `iota` on, `simp` first tries to reduce a `match` by evaluating its discriminants to
constructors, and leaves no proof for that step. `simp` also simplifies the alternatives of a match
ahead of time, so the alternative taken can already be the code after it, executed up to the next
`if`. Both sides of such a step can then be the same matcher of the interpreter (the one that runs
the rest of a block) applied to different discriminants, and the kernel, which compares their
arguments first, ends up evaluating the condition of that `if` on symbolic words: in `Range`, after
a packed field is written in one branch of an `if`/`else` and read back by the `assert`, the check
ran out of memory. So `vc_simp` turns `iota` off and reduces matches with `matchEqn`: the
discriminants first, then the matcher's equation for the alternative, each step with a proof. For
the same reason `sstore` and `sload` are not unfolded but rewritten by a lemma each (`sstore_eq`,
`sload_eq`).
-/

namespace Ratsol.VC

open Lean Meta

/-- Is `ty` the type of an execution outcome, as opposed to a value? -/
def isOutcomeType (ty : Expr) : Bool :=
  ty.isAppOf ``Except || ty.isConstOf ``EvmYul.Yul.State

/-- At an `if` on an execution outcome: take the branch the condition simplifies to, or keep the
    `if` with the simplified condition and enter neither branch. -/
simproc_decl stopIte (ite _ _ _) := fun e => do
  -- the `if` a rewrite by a theorem leaves is annotated
  let e := e.consumeMData
  let_expr ite ty c inst a b := e | return .continue
  unless isOutcomeType ty do return .continue
  let lv := e.getAppFn.constLevels!
  let r ← Simp.simp c
  if r.expr.isTrue then
    let pf := mkAppN (mkConst ``ite_eq_left_of_eq_true lv) #[ty, c, inst, a, b, ← r.getProof]
    return .visit { expr := a, proof? := some pf }
  if r.expr.isFalse then
    let pf := mkAppN (mkConst ``ite_eq_right_of_eq_false lv) #[ty, c, inst, a, b, ← r.getProof]
    return .visit { expr := b, proof? := some pf }
  if r.proof?.isNone then return .done { expr := e }
  -- keep the simplified condition, so that the split and the facts use one form
  let c' := r.expr
  let h₂ ← withLocalDeclD `h c' fun h => do mkLambdaFVars #[h] (← mkEqRefl a)
  let h₃ ← withLocalDeclD `h (mkNot c') fun h => do mkLambdaFVars #[h] (← mkEqRefl b)
  let inst' ← try synthInstance (mkApp (mkConst ``Decidable) c')
    catch _ => pure (mkApp (mkConst ``Classical.propDecidable) c')
  let pf := mkAppN (mkConst ``ite_congr lv) #[ty, c, c', a, b, a, b, inst, inst', ← r.getProof, h₂, h₃]
  return .done { expr := mkApp5 (mkConst ``ite lv) ty c' inst' a b, proof? := some pf }

/-- At a `match` on an execution outcome whose discriminant simplifies to an `if`: rewrite the
    discriminant and stop, so the code after the `if` is not run before the split. -/
simproc_decl pushMatch (_) := fun e => do
  unless e.isApp do return .continue
  let some app ← matchMatcherApp? e | return .continue
  for i in [:app.discrs.size] do
    let d := app.discrs[i]!
    unless isOutcomeType (← whnfR (← inferType d)) do continue
    let r ← Simp.simp d
    unless r.expr.isAppOfArity ``ite 5 do continue
    let f ← withLocalDeclD `x (← inferType d) fun x => do
      mkLambdaFVars #[x] { app with discrs := app.discrs.set! i x }.toExpr
    return .done { expr := f.beta #[r.expr], proof? := some (← mkCongrArg f (← r.getProof)) }
  return .continue

/-- At a `match`: simplify the discriminants, then take the alternative by the matcher's equation,
    each with a proof step. This is what `simp` does with `iota` on, minus its first attempt, which
    reduces the match by evaluating the discriminants and leaves no proof (see the module
    docstring). `vc_simp` turns `iota` off and uses this instead. -/
simproc_decl matchEqn (_) := fun e => do
  unless e.isApp do return .continue
  let .const name _ := e.getAppFn | return .continue
  let some info ← getMatcherInfo? name | return .continue
  if let some r ← Simp.simpMatchDiscrs? info e then return .visit r
  Simp.simpMatchCore name e

/-- The gas refund counter after an `sstore`, which no opcode reads. -/
def sstoreRefund (s : EvmYul.State .Yul) (k v : EvmYul.UInt256) : EvmYul.UInt256 :=
  (s.sstore k v).substate.refundBalance

/-- What `sstore` does to the storage, with the refund counter left as `sstoreRefund`. Its definition
    computes the counter from the word in the slot and from `v`, by a `match` on the account and `if`s
    such as `v = 0`. Unfolded on symbolic values, that leaves the kernel comparing states whose
    accounts or counters it first evaluates: after a packed field is written to one slot and a word
    to another, the check ran out of memory. -/
theorem sstore_eq (s : EvmYul.State .Yul) (k v : EvmYul.UInt256) :
    s.sstore k v = match s.accountMap.find? s.executionEnv.codeOwner with
      | none => s
      | some acc =>
        { s with
          accountMap := s.accountMap.insert s.executionEnv.codeOwner (acc.updateStorage k v)
          substate := { s.substate.addAccessedStorageKey (s.executionEnv.codeOwner, k) with
            refundBalance := sstoreRefund s k v } } := by
  unfold sstoreRefund EvmYul.State.sstore EvmYul.State.lookupAccount
  dsimp only
  generalize s.accountMap.find! s.executionEnv.codeOwner = a
  cases a
  cases s.accountMap.find? s.executionEnv.codeOwner <;> rfl

/-- What `sload` reads, as a `match` on the account that `matchEqn` reduces with a proof. Its
    definition reads through `Option.option`, which `simp` unfolds to that `match` by `rfl`: after a
    packed field is written to one slot, the kernel, asked to compare the two for a read of the next
    slot, evaluated the storage with the first write in it until memory ran out. -/
theorem sload_eq (s : EvmYul.State .Yul) (k : EvmYul.UInt256) :
    s.sload k = ({ s with
        substate := s.substate.addAccessedStorageKey (s.executionEnv.codeOwner, k) },
      match s.accountMap.find? s.executionEnv.codeOwner with
      | none => ⟨0⟩
      | some acc => acc.lookupStorage k) := by
  unfold EvmYul.State.sload EvmYul.State.lookupAccount EvmYul.State.addAccessedStorageKey
  dsimp only
  cases s.accountMap.find? s.executionEnv.codeOwner <;> rfl

/-- `simp` does not look inside `sstoreRefund`. -/
simproc_decl keepRefund (sstoreRefund _ _ _) := fun e => return .done { expr := e }

/-- A comparison of two words chosen by the same condition, as a condition on numbers. -/
theorem ite_ofNat_eq_ofNat (p : Prop) [Decidable p] (a b c : Nat) :
    ((if p then EvmYul.UInt256.ofNat a else EvmYul.UInt256.ofNat b) = EvmYul.UInt256.ofNat c)
      = if p then a % 2 ^ 256 = c % 2 ^ 256 else b % 2 ^ 256 = c % 2 ^ 256 := by
  by_cases h : p <;> simp [h]

/-- `eq(a, b)` with `b` chosen by a condition, as in `solc`'s check that a `bool` argument is clean
    (`eq(x, iszero(iszero(x)))`): compare in each branch, where `eq_ofNat` evaluates it. -/
theorem eq_ite (p : Prop) [Decidable p] (a b c : EvmYul.UInt256) :
    a.eq (if p then b else c) = if p then a.eq b else a.eq c := by
  split <;> rfl

/-- `solc`'s check of a product, `iszero(or(iszero(x), eq(y, div(mul(x, y), x))))`: it panics when the
    product does not fit in a word. `a` and `b` are the values of the words `x` and `y`. -/
theorem checked_mul {x y a b : Nat} [Decidable (a = 0)] [Decidable (b = x * y
        % 115792089237316195423570985008687907853269984665640564039457584007913129639936 / a
        % 115792089237316195423570985008687907853269984665640564039457584007913129639936)]
    (ha : x % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = a)
    (hb : y % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = b) :
    ((if a = 0 then EvmYul.UInt256.ofNat 1 else .ofNat 0).lor
      (if b = x * y
          % 115792089237316195423570985008687907853269984665640564039457584007913129639936 / a
          % 115792089237316195423570985008687907853269984665640564039457584007913129639936
        then .ofNat 1 else .ofNat 0)).isZero
      = if a * b < 115792089237316195423570985008687907853269984665640564039457584007913129639936
        then .ofNat 0 else .ofNat 1 := by
  have hN : 115792089237316195423570985008687907853269984665640564039457584007913129639936 > 0 := by decide
  have hlt := Nat.mod_lt x hN
  have hlt' := Nat.mod_lt y hN
  have hp : x * y % 115792089237316195423570985008687907853269984665640564039457584007913129639936
      = a * b % 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
    rw [← ha, ← hb, ← Nat.mul_mod]
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · have h : a * b < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
      rw [h0, Nat.zero_mul]; exact hN
    rw [ite_eq_left h0, ite_eq_left h]
    split <;> rfl
  rw [ite_eq_right (by omega : ¬a = 0)]
  by_cases h : a * b < 115792089237316195423570985008687907853269984665640564039457584007913129639936
  · rw [ite_eq_left (by rw [hp, Nat.mod_eq_of_lt h, Nat.mul_div_cancel_left _ h0]; omega),
      ite_eq_left h]
    rfl
  · -- the quotient of the reduced product is smaller than `b`
    have hm := Nat.mod_lt (a * b) hN
    have hq : a * b % 115792089237316195423570985008687907853269984665640564039457584007913129639936 / a < b :=
      Nat.div_lt_of_lt_mul (by omega)
    rw [ite_eq_right (by rw [hp]; exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hq)),
      ite_eq_right h]
    rfl

/-- `checked_mul` for the flag inside `iszero`: the product fits in a word. -/
theorem checked_mul_flag {x y a b : Nat} [Decidable (a = 0)] [Decidable (b = x * y
        % 115792089237316195423570985008687907853269984665640564039457584007913129639936 / a
        % 115792089237316195423570985008687907853269984665640564039457584007913129639936)]
    (ha : x % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = a)
    (hb : y % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = b) :
    (if a = 0 then EvmYul.UInt256.ofNat 1 else .ofNat 0).lor
      (if b = x * y
          % 115792089237316195423570985008687907853269984665640564039457584007913129639936 / a
          % 115792089237316195423570985008687907853269984665640564039457584007913129639936
        then .ofNat 1 else .ofNat 0)
      = if a * b < 115792089237316195423570985008687907853269984665640564039457584007913129639936
        then .ofNat 1 else .ofNat 0 := by
  have h := checked_mul ha hb
  revert h
  split <;> split <;> split <;> decide

/-- `add(a, b)` with `b` a number chosen by a condition, as in a quotient rounded up
    (`add(q, iszero(iszero(mulmod(x, y, d))))`): one number, that `add_ofNat` adds. -/
theorem add_ite (p : Prop) [Decidable p] (a : EvmYul.UInt256) (b c : Nat) :
    a.add (if p then .ofNat b else .ofNat c) = a.add (.ofNat (if p then b else c)) := by
  split <;> rfl

/-- A condition that `simp` leaves as `if p then True else False`. -/
theorem ite_true_false (p : Prop) [Decidable p] : (if p then True else False) = p := by
  by_cases h : p <;> simp [h]

/-- A condition that `simp` leaves as `if p then False else True`. -/
theorem ite_false_true (p : Prop) [Decidable p] : (if p then False else True) = ¬p := by
  by_cases h : p <;> simp [h]

/-- A slot word is below `2 ^ 256`, as a literal (the form `vc_simp` leaves). -/
theorem slotWord_mod (σ : EvmYul.Storage) (k : EvmYul.UInt256) :
    Ratsol.Spec.slotWord σ k % 115792089237316195423570985008687907853269984665640564039457584007913129639936
      = Ratsol.Spec.slotWord σ k := Nat.mod_eq_of_lt (Ratsol.Spec.slotWord_lt σ k)

/-- A selector is below `2 ^ 256` (written as the literal `vc_simp` leaves). The selector of
    symbolic calldata, which `vc_prove` gives by `selector_eq`, is read through `ofNat`, so it
    appears modulo `2 ^ 256`. -/
theorem selectorOf_mod (cd : ByteArray) :
    Ratsol.Abi.selectorOf cd % 115792089237316195423570985008687907853269984665640564039457584007913129639936
      = Ratsol.Abi.selectorOf cd :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Ratsol.Abi.selectorOf_lt cd) (by decide))

/-- An address is below `2 ^ 256`, as a literal. -/
theorem addr_val_mod (a : EvmYul.AccountAddress) :
    a.val % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = a.val :=
  Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))

/-- The number of the address made from a word, as a statement reads an address stored in a slot
    (`AccountAddress.ofUInt256`): the word's low 160 bits. -/
theorem ofUInt256_ofNat_val (n : Nat) :
    (EvmYul.AccountAddress.ofUInt256 (.ofNat n)).val
      = n % 1461501637330902918203684832716283019655932542976 := by
  have hA : EvmYul.AccountAddress.size = 2 ^ 160 := by decide
  rw [EvmYul.AccountAddress.ofUInt256, Fin.val_ofNat, hA, Nat.mod_mod, Ratsol.UInt256.val_ofNat,
    Nat.mod_mod_of_dvd _ (by decide)]
  rfl

/-- `solc` cleans an address argument with a mask (`x % 2 ^ 160` after `andMask`); for an argument
    known to fit, the cleaned value is the argument. -/
theorem mod_addr_of_lt {x : Nat} (h : x < 1461501637330902918203684832716283019655932542976) :
    x % 1461501637330902918203684832716283019655932542976 = x := Nat.mod_eq_of_lt h

/-- The keys of an entry `m[a][b]` of a mapping inside a mapping, without the remainder that `vc_simp`
    leaves on an argument: what a statement assumes of the entry's slot is a hypothesis about the key as
    it is written there. (For an entry of a mapping at a static slot, `vc_omega` compares the keys.) -/
theorem nested_key_mod (p k : EvmYul.UInt256) (x : Nat) :
    Ratsol.Layout.mappingSlot (Ratsol.Layout.mappingSlot p k) (.ofNat
        (x % 115792089237316195423570985008687907853269984665640564039457584007913129639936))
      = Ratsol.Layout.mappingSlot (Ratsol.Layout.mappingSlot p k) (.ofNat x) := by
  exact congrArg (Ratsol.Layout.mappingSlot _) ((Ratsol.UInt256.ofNat_eq_ofNat _ x).2 (Nat.mod_mod _ _))

theorem nested_outer_key_mod (p k : EvmYul.UInt256) (x : Nat) :
    Ratsol.Layout.mappingSlot (Ratsol.Layout.mappingSlot p (.ofNat
        (x % 115792089237316195423570985008687907853269984665640564039457584007913129639936))) k
      = Ratsol.Layout.mappingSlot (Ratsol.Layout.mappingSlot p (.ofNat x)) k := by
  exact congrArg (fun a => Ratsol.Layout.mappingSlot (Ratsol.Layout.mappingSlot p a) k)
    ((Ratsol.UInt256.ofNat_eq_ofNat _ x).2 (Nat.mod_mod _ _))

/-- The discharger of `vc_simp`'s rewrites: `yul_exec`'s, then the active words of memory
    (`vc_mem_disch`), then arithmetic with the context (`vc_omega`), for example the bound of an
    address key of a mapping slot, then both for the active words an address that is not a literal
    needs (`vc_mem_omega`). -/
syntax "vc_simp_disch" : tactic
macro_rules
  | `(tactic| vc_simp_disch) => `(tactic| first
    | decide | vc_mem_disch | (simp; done) | vc_omega | vc_mem_omega)

/-- `vc_simp [extra lemmas]`: one step of symbolic execution that stops at the `if`s whose
    condition it cannot decide (see the module docstring). `Fin.val_eq_zero_iff` is off: it would turn
    `caller.val = 0`, that the caller is the zero address, into an equation of addresses, which
    `vc_omega` does not read. -/
syntax (name := vcSimp) "vc_simp" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

macro_rules
  | `(tactic| vc_simp []) => `(tactic| vc_simp [Option.option])
  | `(tactic| vc_simp [$extra,*]) => `(tactic|
      yul_exec_core (config := { maxSteps := 2000000, implicitDefEqProofs := false, iota := false })
        (disch := vc_simp_disch)
        [$extra,*, ↓Ratsol.VC.stopIte, ↓Ratsol.VC.pushMatch, ↓Ratsol.VC.matchEqn,
        ↓Ratsol.VC.exec_switch_var, Ratsol.VC.execCases_nil, ↓Ratsol.VC.execCases_cons,
        ↓Ratsol.VC.mulDivCall, ↓Ratsol.VC.sqrtCall, ↓Ratsol.VC.sstore_eq, ↓Ratsol.VC.keepRefund,
        ↓Ratsol.VC.sload_eq, Ratsol.VC.loadImmutableOp_apply, Ratsol.VC.setImmutableOp_apply,
        Ratsol.Spec.slotWord_insert, Ratsol.Yul.AccountAddress.compare_self, Ratsol.VC.logOp_eq, ↓Ratsol.VC.keepLog,
        Ratsol.VC.logged_logSeries, Ratsol.VC.accessed_logSeries, Ratsol.VC.default_logSeries, Ratsol.VC.emitted_nil_nil,
        Ratsol.VC.emitted_nil_cons, Ratsol.VC.emitted_cons_nil, Ratsol.VC.emitted_cons_cons,
        Ratsol.VC.matches_logEntry, Ratsol.VC.dataWords_topic, Ratsol.VC.dataWords_data,
        Ratsol.VC.dataWords_nil, Ratsol.VC.topicsHold_anonymous, Ratsol.VC.topicsHold_nil,
        Ratsol.VC.topicsHold_cons, Ratsol.VC.argsHold_nil, Ratsol.VC.argsHold_nil_cons,
        Ratsol.VC.argsHold_topic_nil, Ratsol.VC.argsHold_topic, Ratsol.VC.argsHold_data,
        Ratsol.VC.isWord_num, Ratsol.VC.isWord_scaled, Ratsol.VC.isWord_signed,
        Ratsol.Yul.mstore_memory_eq, Ratsol.Yul.keccak256_fst, Ratsol.Yul.keccak256_memory,
        Ratsol.Yul.write_empty_64, Ratsol.Yul.write_words_0, Ratsol.Yul.write_words_32,
        Ratsol.Yul.read_words_64, Ratsol.Yul.write_words_append_0,
        Ratsol.Yul.write_words_append_32, Ratsol.Yul.read_words_append_64,
        Ratsol.Yul.write_past_words, Ratsol.Yul.write_past_words_append,
        Ratsol.VC.lookupAt_words_append_64, Ratsol.Yul.return_word_at_128, Ratsol.Yul.mload_fst,
        Ratsol.Yul.mload_memory, Ratsol.VC.lookupMemory_eq_lookupAt, Ratsol.VC.lookupAt_words_64,
        Ratsol.VC.lookupAt_eq_wordAt, Ratsol.Yul.wordAt_mk_nil, Ratsol.Yul.wordAt_empty,
        Ratsol.Yul.wordAt_write_word, Ratsol.Yul.wordAt_toByteArray,
        Ratsol.Yul.wordAt_write_of_disjoint, Ratsol.Yul.wordAt_write_inside,
        Ratsol.Yul.wordAt_writeWord, Ratsol.Yul.wordAt_writeWord_of_disjoint,
        Ratsol.Yul.wordAt_words_0, Ratsol.Yul.wordAt_words_32, Ratsol.Yul.wordAt_words_64,
        Ratsol.Yul.wordAt_words_append_le, Ratsol.Yul.wordAt_words_append_ge,
        Ratsol.Yul.wordAt_words_ge, Ratsol.VC.read_two_words, Ratsol.Yul.readWithPadding_word,
        EvmYul.Yul.ternaryMachineStateOp, EvmYul.Yul.ternaryCopyOp, Ratsol.VC.mcopy_memory,
        Ratsol.VC.calldatacopy_eq, Ratsol.VC.copyCalldata_memory,
        Ratsol.VC.returnBytes_words, Ratsol.VC.returnBytes_short, Ratsol.VC.readWords_one, Ratsol.VC.readWords_more,
        Ratsol.VC.word_append_inj, Ratsol.VC.exists_word_left, Ratsol.VC.exists_word_left_and,
        Ratsol.VC.exists_bound_left, Ratsol.VC.bounds_word, Ratsol.VC.bounds_word_and,
        Ratsol.VC.evmReturn_returnBytes, Ratsol.Yul.read_writeWord,
        Ratsol.VC.error_revert_H_return, Ratsol.VC.panic_revert_H_return,
        Ratsol.Layout.mappingSlot_fold, Ratsol.Layout.memberSlot_zero, Ratsol.VC.add_mappingSlot,
        Ratsol.VC.add_mappingSlot', Ratsol.VC.add_memberSlot, Ratsol.VC.nested_key_mod, Ratsol.VC.nested_outer_key_mod,
        Ratsol.Spec.getD_find?_eq_slotWord, Ratsol.Spec.slotWord_updateStorage,
        Ratsol.VC.slotWord_mod, Ratsol.VC.addr_val_mod, Ratsol.VC.mod_addr_of_lt, Ratsol.VC.andMask,
        Ratsol.VC.ofUInt256_ofNat_val, Ratsol.VC.selectorOf_mod,
        -Fin.val_eq_zero_iff,
        -Ratsol.UInt256.signextend_ofNat, -Ratsol.UInt256.slt_ofNat, -Ratsol.UInt256.sgt_ofNat,
        Ratsol.VC.signextend_eq_signExtend, Ratsol.VC.slt_eq_signedValue,
        Ratsol.VC.sgt_eq_signedValue, Ratsol.VC.reduceSignedValue, Ratsol.VC.signExtend_mod,
        Ratsol.VC.signExtend_mod_word, Ratsol.VC.signedValue_signExtend,
        Ratsol.VC.signedValue_add_signExtend, Ratsol.VC.signedValue_sub_signExtend,
        Ratsol.VC.add_signExtend_mod, Ratsol.VC.sub_signExtend_mod, Ratsol.VC.joinFlags,
        Ratsol.VC.land_flags, Ratsol.VC.land_flag_one, Ratsol.VC.land_flag_not_left,
        Ratsol.VC.land_flag_not_right,
        Ratsol.VC.lor_flag_not_left, Ratsol.VC.lor_flag_not_right,
        Ratsol.VC.eq_ite, Ratsol.VC.add_ite, Ratsol.VC.checked_mul_flag,
        Ratsol.VC.logTop_ge, Ratsol.VC.logTop_mod, Ratsol.VC.log2_6, Ratsol.VC.log2_5,
        Ratsol.VC.log2_4, Ratsol.VC.log2_3, Ratsol.VC.log2_2, Ratsol.VC.log2_table,
        Ratsol.VC.ite_ofNat_eq_ofNat, Ratsol.VC.ite_true_false,
        Ratsol.VC.ite_false_true,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.div_one, Nat.mul_one, Nat.pow_two,
        Nat.mod_mod_of_dvd])

end Ratsol.VC
