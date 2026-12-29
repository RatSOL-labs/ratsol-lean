import Ratsol.Replay.Emit
import Ratsol.Spec.Statement
import Ratsol.Yul.Memory

/-!
# Replaying a counterexample

The theorem a specification asks for a function `f` (`Ratsol.Spec.FunSpec.statement`) is about every
call: every storage, caller, value and arguments. A counterexample is one call on which it fails.
`replay` runs the call on the semantics, exactly as the statement does (`Ratsol.Spec.call`), and
evaluates the specification on it (`Formula.truth?`). Its verdict:

- `violated`: the statement fails on this call, in the way the `Violation` says;
- `holds`: the statement holds on this call;
- `unknown`: a clause cannot be evaluated on this call (a `forall` none of whose candidates is a
  counterexample, `Ratsol.Replay.Eval`), or the call runs out of fuel;
- `notACall`: the statement is not about this call: an argument is not a value of its type, the
  contract is at another address or has immutables where the statement fixes them, the
  call does not give each ghost variable a value, the slots of the entries `m[a][b]` the specification
  names collide, or the invariant or `requires` does not hold before it.

A call that runs out of fuel fails the statement, which asks for a call that ends. But the fuel is a
bound of the semantics, not of the EVM, where the same call may end as the specification says: a long
loop or a deep recursion is enough. So such a call is no counterexample to report, whether or not
`reverts_if` holds.

If the function has `emits` clauses, a call that does not revert must also leave the log they describe
(`emittedTruth?`).

For a specification with an invariant, a call that does not revert must also keep it: the
invariant is evaluated after the call, with the ghost variables updated, like `ensures`. A sum over
a mapping is computed from the slots of the storage, before or after the call, if each is a static
slot, the entry of a mapping for one of the call's values or a slot after it of a struct there
(`Ratsol.Replay.sumOver?`); otherwise a
call whose verdict depends on it is `unknown`.

`replay_violated` proves that a `violated` verdict is right: the statement is false, under the
collision freedom of keccak256 the theorem assumes (see below), on which the value of a sum
depends. So a counterexample replay confirms needs no trust in how it was found (by a solver, by
hand). What is trusted is that `replay` computed its verdict correctly: it runs as compiled code,
keccak256 included, not in the kernel.

The storage of a counterexample is given by the places a specification names (`Place`): a slot, or
the entry of a mapping for a key, whose slot is computed with keccak256 as the semantics computes it
(`mappingSlot`), or a slot after it, of a member of the struct there (`memberSlot`). Every other slot
holds 0.

For a contract with a mapping, the theorem `ratsol verify` proves assumes `MappingSlotsInjective n`
(`Ratsol.Spec.Checked.statement`): collision freedom of keccak256 on the slots of the mappings. A
counterexample refutes `c.statementAnywhere code f` under that hypothesis (`MappingSlotsInjective 0`, which holds,
for a contract without a mapping), so it refutes the theorem as long as the hypothesis holds, which
it is believed to. The same goes for `NestedSlotsApart n`, about the entries `m[a][b]` whose keys are
values of the call: with it, the replay knows that the call meets what the statement of a function
that reads such entries assumes of their slots (`FunSpec.slots`).
For a contract with a mapping to a struct of several slots, the theorem also assumes
`MemberSlotsInjective n w`, and so does `replay_violated`: a sum is known although members were written.
-/

namespace Ratsol.Replay

open EvmYul EvmYul.Yul Ratsol.Abi Ratsol.Layout Ratsol.Spec Ratsol.Yul

/-- A place in storage, as a specification names it. -/
inductive Place where
  /-- The slot `n`. -/
  | slot (n : Nat)
  /-- The entry for `key` of the mapping at slot `p`. -/
  | entry (p key : Nat)
  /-- The `i`-th slot, counted from 0, of the struct for `key` in the mapping at slot `p`. -/
  | member (p key i : Nat)
  deriving DecidableEq, Repr

/-- The slot a place is at. -/
def Place.key : Place → UInt256
  | .slot n => .ofNat n
  | .entry p key => mappingSlot (.ofNat p) (.ofNat key)
  | .member p key i => memberSlot (.ofNat p) (.ofNat key) i

/-- One call: who calls with which value and arguments, on which storage. -/
structure Counterexample where
  caller : AccountAddress
  value : UInt256
  /-- The arguments, in the order of the parameters. -/
  args : List Nat
  /-- The words of the storage before the call, by place; every other slot holds 0. A later entry
      for the same slot replaces an earlier one. -/
  storage : List (Place × Nat)
  /-- Values for `forall` to try, besides the caller, the arguments and the keys of the storage's
      mapping entries. -/
  witnesses : List Nat := []
  /-- The values of the ghost variables before the call, in the order they are declared. -/
  ghosts : List Int := []
  /-- The calldata of a call to `fallback`. That of any other call is given by its arguments. -/
  calldata : ByteArray := .empty
  /-- The contract's address. -/
  self : AccountAddress := contractAddr
  /-- The values of the contract's immutables, by the word that names each; any other is 0. -/
  immutables : List (Nat × Nat) := []

/-- The values of the immutables, as the state of the call has them. -/
def Counterexample.immutableWords (cx : Counterexample) : Storage :=
  cx.immutables.foldl (init := ∅) fun m (n, v) => m.insert (.ofNat n) (.ofNat v)

/-- The storage before the call. A word of 0 is no entry, as `sstore` leaves it. -/
def Counterexample.storageBefore (cx : Counterexample) : Storage :=
  cx.storage.foldl (init := ∅) fun σ (p, v) =>
    if v % 2 ^ 256 = 0 then σ.erase p.key else σ.insert p.key (.ofNat v)

/-- The values `forall` tries: the caller, the arguments, the keys of the mapping entries and the
    witnesses. -/
def Counterexample.candidates (cx : Counterexample) : List Nat :=
  let keys := cx.storage.filterMap fun
    | (.entry _ k, _) | (.member _ k _, _) => some k
    | _ => none
  cx.caller.val :: cx.args ++ keys ++ cx.witnesses

/-- Each argument is a value of its type. -/
def argsFit : List SolType → List Nat → Bool
  | [], [] => true
  | t :: ts, x :: xs => decide (x < t.bound) && argsFit ts xs
  | _, _ => false

theorem forallArgs_apply : ∀ (ts : List SolType) (xs : List Nat) (k : List Nat → Prop),
    argsFit ts xs = true → forallArgs ts k → k xs
  | [], [], _, _, h => h
  | t :: ts, x :: xs, k, hfit, h => by
    simp only [argsFit, Bool.and_eq_true, decide_eq_true_eq] at hfit
    exact forallArgs_apply ts xs (fun ys => k (x :: ys)) hfit.2 (h x hfit.1)
  | [], _ :: _, _, hfit, _ | _ :: _, [], _, hfit, _ => by simp [argsFit] at hfit

theorem assuming_apply {p : Formula} {env : Env} {q : Prop} (hp : p.holds env)
    (h : assuming p env q) : q := by
  unfold assuming at h
  split at h
  · exact h
  · exact h hp

/-- The value a call returned, if its return data `d` is the ABI encoding of a value of type `t`. -/
def returnedValue? (t : SolType) (d : ByteArray) : Option Nat :=
  let x := t.decode (uInt256OfByteArray d).toNat
  if x < t.bound ∧ (UInt256.ofNat (t.encode x)).toByteArray.data = d.data then some x else none

/-- The values a call returned, if its return data is the ABI encoding of values of the types given, 32
bytes each. -/
def returnedValues? : List SolType → ByteArray → Option (List Nat)
  | [], _ => some []
  | [t], d => (returnedValue? t d).map ([·])
  | t :: t' :: ts, d => do
    let x ← returnedValue? t (d.extract 0 32)
    return x :: (← returnedValues? (t' :: ts) (d.extract 32 d.size))

/-- How a call fails the statement of its function. -/
inductive Violation where
  /-- `reverts_if` holds, but the call did not revert. -/
  | notReverted
  /-- `reverts_if` does not hold, but the call reverted, with this revert data. -/
  | reverted (data : ByteArray)
  /-- `reverts_if` does not hold, and the call failed with an exception other than `revert`. A call
      that runs out of fuel is not a violation (`ranOutOfFuel`). -/
  | failed
  /-- `reverts_if` does not hold, and the call did not return values of the function's types. -/
  | badReturn
  /-- `reverts_if` does not hold, and `ensures` does not hold after the call. -/
  | ensuresFails
  /-- `reverts_if` does not hold and the call returned, but its events are not the ones of the `emits`
      clauses (and `ensures` is not false). -/
  | wrongEvents
  /-- `reverts_if` does not hold and the call returned, but the invariant does not hold after it
      (and neither `ensures` nor `emits` is false). -/
  | invariantBroken

inductive Verdict where
  | violated (v : Violation)
  | holds
  | unknown (why : String)
  | notACall (why : String)

theorem forallGhosts_apply : ∀ (n : Nat) (gs : List Int) (k : List Int → Prop),
    gs.length = n → forallGhosts n k → k gs
  | 0, [], _, _, h => h
  | n + 1, g :: gs, k, hlen, h =>
    forallGhosts_apply n gs (fun hs => k (g :: hs)) (by simpa using hlen) (h g)
  | 0, _ :: _, _, hlen, _ | _ + 1, [], _, hlen, _ => by simp at hlen

theorem andAlso_holds {q : Prop} {p : Formula} {env : Env} (h : andAlso q p env) :
    q ∧ p.holds env := by
  unfold andAlso at h
  split at h
  · exact ⟨h, trivial⟩
  · exact h

theorem andEmitted_holds {q : Prop} {es : List EmitSpec} {env : Env} {logs : List LogEntry}
    (h : andEmitted q es env logs) :
    q ∧ (es ≠ [] → Emitted env.self (es.map (·.expected env)) logs) := by
  cases es with
  | nil => exact ⟨h, fun h => absurd rfl h⟩
  | cons => exact ⟨h.1, fun _ => h.2⟩

/-- The `n` of the keccak256 hypothesis of `c`'s theorems, `MappingSlotsInjective n`: 0 if they have
    none. -/
def slotsOf (c : Checked) : Nat := c.slotsHyp.getD 0

/-- The most slots that an entry of one of the contract's mappings takes: the `w` of `MemberSlotsInjective
    n w`, or 1 if the theorems do not have that hypothesis. -/
def spanOf (c : Checked) : Nat := c.membersHyp.getD 1

/-- Runs the call of `cx` to `f` on `code`, as `f`'s statement does. -/
def run (code : Ast.YulContract) (f : FunSpec) (cx : Counterexample) :
    Except Yul.Exception (Yul.State × List Literal) :=
  match f.entry with
  | .selector n => call code cx.storageBefore cx.caller cx.value n
      (encodeArgs (f.params.map (·.type)) cx.args) cx.self cx.immutableWords
  | .receive => callWith code cx.storageBefore cx.caller cx.value .empty cx.self cx.immutableWords
  | .fallback _ _ => callWith code cx.storageBefore cx.caller cx.value cx.calldata
      cx.self cx.immutableWords

/-- The call of `cx` reaches a function by `e`, as far as its calldata decides that. -/
def reaches (e : Entry) (cx : Counterexample) : Bool :=
  match e with
  | .selector _ | .receive => true
  | .fallback selectors hasReceive =>
    decide (cx.calldata.size < 2 ^ 256 ∧ Unmatched selectors hasReceive cx.calldata)

theorem forallCalls_apply {code : Ast.YulContract} {f : FunSpec} {cx : Counterexample}
    {k : Except Yul.Exception (Yul.State × List Literal) → Prop} (hr : reaches f.entry cx = true)
    (h : f.entry.forallCalls code cx.storageBefore cx.caller cx.value
      (encodeArgs (f.params.map (·.type)) cx.args) cx.self cx.immutableWords k) : k (run code f cx) := by
  unfold run
  cases he : f.entry with
  | selector n => simpa only [he, Entry.forallCalls] using h
  | receive => simpa only [he, Entry.forallCalls] using h
  | fallback selectors hasReceive =>
    simp only [he, reaches, decide_eq_true_eq] at hr
    simp only [he] at h
    exact h cx.calldata hr.1 hr.2

/-- `true` iff the call stopped because the fuel it runs with was used up. The semantics passes this
    exception on from wherever it is raised, so no other outcome hides it. -/
def ranOutOfFuel : Except Yul.Exception (Yul.State × List Literal) → Bool
  | .error .OutOfFuel => true
  | _ => false

/-- The call of `cx` as a specification's expressions see it, before the call. -/
def Counterexample.env (cx : Counterexample) : Env :=
  ⟨cx.storageBefore, cx.storageBefore, cx.caller, cx.value, cx.args, [], [], cx.ghosts,
    cx.self, cx.immutableWords⟩

/-- Whether the log `logs` is what the clauses `es` say, if there are any. -/
def eventsTruth? (slots span : Nat) (cs : List Nat) (env : Env) (es : List EmitSpec)
    (logs : List LogEntry) : Option Bool :=
  if es.isEmpty then some true else emittedTruth? slots span cs env es logs

/-- The verdict on a call that did not revert, ended with storage `σ'` and the log `logs`, and returned
    `rs`: whether `ensures`, `emits` and the invariant `inv` hold after the call. All must, so a call
    after which one of them is false breaks the statement even if another cannot be decided, as
    `ensures` with a `forall` over addresses often cannot: `ensures` is judged first, then `emits`. -/
def ensuresVerdict (slots span : Nat) (inv : Formula) (f : FunSpec) (cx : Counterexample) (σ' : Storage)
    (rs : List Nat) (logs : List LogEntry) : Verdict :=
  let env' := { cx.env with post := σ', results := rs }
  let ens := f.ensures.truth? slots span cx.candidates env'
  let events := eventsTruth? slots span cx.candidates env' f.emits logs
  if ens = some false then .violated .ensuresFails
  else if events = some false then .violated .wrongEvents
  else
    match f.updates.mapM (·.value? slots span cx.candidates env') with
    | none => .unknown "the ghost variables cannot be updated on this call"
    | some gs =>
      match inv.truth? slots span cx.candidates { env' with ghosts := gs } with
      | some false => .violated .invariantBroken
      | some true =>
        if ens ≠ some true then .unknown "ensures cannot be evaluated on this call"
        else if events = some true then .holds
        else .unknown "emits cannot be evaluated on this call"
      | none => .unknown "the invariant cannot be evaluated after this call"

/-- Runs the call of `cx` to `f` on `code` and judges it against `f`'s statement, for the
    specification `c`. -/
def replay (code : Ast.YulContract) (c : Checked) (f : FunSpec) (cx : Counterexample) : Verdict :=
  let slots := slotsOf c
  let span := spanOf c
  if !argsFit (f.params.map (·.type)) cx.args then
    .notACall "the arguments are not values of the parameters' types"
  else if !reaches f.entry cx then
    .notACall "the calldata does not run the function"
  else if c.ownAddress = false ∧ cx.self ≠ contractAddr then
    .notACall "the theorem is about a contract at another address"
  else if c.hasImmutables = false ∧ cx.immutables ≠ [] then
    .notACall "the contract has no immutables"
  else if cx.ghosts.length ≠ c.ghosts.length then
    .notACall "the call does not give each ghost variable a value"
  else
    match f.slots.truth? slots span cx.candidates cx.env with
    | some false => .notACall "the slots of the mapping entries collide"
    | none => .unknown "whether the slots of the mapping entries collide is not known"
    | some true =>
    match c.invariant.truth? slots span cx.candidates cx.env with
    | some false => .notACall "the invariant does not hold before the call"
    | none => .unknown "the invariant cannot be evaluated before this call"
    | some true =>
    match f.requires.truth? slots span cx.candidates cx.env with
    | some false => .notACall "requires does not hold"
    | none => .unknown "requires cannot be evaluated on this call"
    | some true =>
      if ranOutOfFuel (run code f cx) then .unknown "the call runs out of fuel"
      else
      match f.revertsIf.truth? slots span cx.candidates cx.env with
      | none => .unknown "reverts_if cannot be evaluated on this call"
      | some true => if callReverted (run code f cx) then .holds else .violated .notReverted
      | some false =>
        match storageAfter (run code f cx) cx.self with
        | none => match revertData (run code f cx) with
          | some d => .violated (.reverted d)
          | none => .violated .failed
        | some σ' =>
          match f.returns with
          | [] => ensuresVerdict slots span c.invariant f cx σ' [] (logsAfter (run code f cx))
          | t :: ts =>
            if (t :: ts).all fun u => decide u.WellFormed then
              match (returnData (run code f cx)).bind (returnedValues? (t :: ts)) with
              | none => .violated .badReturn
              | some rs => ensuresVerdict slots span c.invariant f cx σ' rs (logsAfter (run code f cx))
            else .unknown "the return type is not one a specification can describe"

/-- A value of `t` is what is read from its ABI word. -/
theorem returnedValue?_encode {t : SolType} (ht : t.WellFormed) {x : Nat} (hx : x < t.bound) :
    returnedValue? t (UInt256.ofNat (t.encode x)).toByteArray = some x := by
  unfold returnedValue?
  rw [uInt256OfByteArray_toByteArray, decode_encode ht hx]
  simp [hx]

theorem existsResults_iff : ∀ (ts : List SolType) (k : List Nat → Prop),
    existsResults ts k ↔ ∃ rs, argsFit ts rs = true ∧ k rs
  | [], k => ⟨fun h => ⟨[], rfl, h⟩, fun ⟨rs, h, hk⟩ => by
      cases rs with
      | nil => exact hk
      | cons => simp [argsFit] at h⟩
  | t :: ts, k => by
    simp only [existsResults, existsResults_iff ts]
    constructor
    · rintro ⟨x, hx, rs, hrs, hk⟩
      exact ⟨x :: rs, by simp [argsFit, hx, hrs], hk⟩
    · rintro ⟨_ | ⟨x, rs⟩, h, hk⟩
      · simp [argsFit] at h
      · simp only [argsFit, Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨x, h.1, rs, h.2, hk⟩

/-- Values of the types `ts` are what is read from their ABI words. -/
theorem returnedValues?_encode : ∀ (ts : List SolType) (rs : List Nat), (∀ t ∈ ts, t.WellFormed) →
    argsFit ts rs = true → returnedValues? ts (wordBytes (encodeArgs ts rs)) = some rs
  | [], [], _, _ => rfl
  | [t], [x], ht, h => by
    simp only [argsFit, Bool.and_true, decide_eq_true_eq] at h
    simp only [encodeArgs, wordBytes, returnedValues?, returnedValue?_encode (ht t (by simp)) h,
      Option.map_some]
  | t :: t' :: ts, x :: y :: rs, ht, h => by
    have hfit : x < t.bound ∧ argsFit (t' :: ts) (y :: rs) = true := by
      simpa [argsFit] using h
    have ih := returnedValues?_encode (t' :: ts) (y :: rs) (fun u hu => ht u (by simp [hu])) hfit.2
    simp only [encodeArgs, wordBytes, returnedValues?] at ih ⊢
    generalize hw : wordBytes (t'.encode y :: encodeArgs ts rs) = rest at ih ⊢
    have hs := Ratsol.Yul.size_toByteArray (UInt256.ofNat (t.encode x))
    have h1 : ((UInt256.ofNat (t.encode x)).toByteArray ++ rest).extract 0 32
        = (UInt256.ofNat (t.encode x)).toByteArray := by
      rw [← hs]; exact ByteArray.extract_append_eq_left rfl
    have h2 : ((UInt256.ofNat (t.encode x)).toByteArray ++ rest).extract 32
        ((UInt256.ofNat (t.encode x)).toByteArray ++ rest).size = rest := by
      apply ByteArray.extract_append_eq_right hs.symm
      rw [ByteArray.size_append]
    rw [h1, h2, returnedValue?_encode (ht t (by simp)) hfit.1, ih]
    rfl
  | [], _ :: _, _, h | _ :: _, [], _, h | [_], _ :: _ :: _, _, h | _ :: _ :: _, [_], _, h => by
    simp [argsFit] at h

/-- Values `value?` computes for a list of terms are their values. -/
theorem map_eval_of_mapM {slots span : Nat} {cs : List Nat} {env : Env}
    (hinj : MappingSlotsInjective slots) (hnested : EntriesApart slots span cs) :
    ∀ (ts : List Term) (vs : List Int), ts.mapM (·.value? slots span cs env) = some vs →
      ts.map (·.eval env) = vs
  | [], vs, h => by
    simp only [List.mapM_nil] at h
    cases h; rfl
  | t :: ts, vs, h => by
    rw [List.mapM_cons] at h
    rcases ht : t.value? slots span cs env with _ | v
    · simp [ht] at h
    rcases hts : ts.mapM (·.value? slots span cs env) with _ | ws
    · simp [ht, hts] at h
    simp only [ht, hts, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
      at h
    subst h
    rw [List.map_cons, Term.value?_sound slots span cs hinj hnested t env v ht, map_eval_of_mapM hinj hnested ts ws hts]

theorem ensuresVerdict_violated {slots span : Nat} {inv : Formula} {f : FunSpec} {cx : Counterexample}
    (hinj : MappingSlotsInjective slots) (hnested : EntriesApart slots span cx.candidates) {σ' : Storage}
    {rs : List Nat} {logs : List LogEntry} {v : Violation}
    (h : ensuresVerdict slots span inv f cx σ' rs logs = .violated v) :
    let env' : Env := { cx.env with post := σ', results := rs }
    ¬ andAlso (andEmitted (f.ensures.holds env') f.emits env' logs) inv { env' with ghosts := f.updates.map (·.eval env') } := by
  intro env' hpost
  obtain ⟨he, hi⟩ := andAlso_holds hpost
  obtain ⟨he, hl⟩ := andEmitted_holds he
  unfold ensuresVerdict at h
  dsimp only at h
  split at h
  · rename_i he'
    exact absurd he (by simpa using Formula.truth?_sound _ _ _ hinj hnested _ _ _ he')
  split at h
  · rename_i _ hl'
    unfold eventsTruth? at hl'
    split at hl'
    · cases hl'
    · rename_i hne
      exact absurd (hl (by simpa using hne))
        (by simpa using emittedTruth?_sound hinj hnested _ _ _ _ hl')
  · split at h
    · cases h
    · rename_i gs hgs
      rw [map_eval_of_mapM hinj hnested _ _ hgs] at hi
      split at h
      · rename_i hi'
        exact absurd hi (by simpa using Formula.truth?_sound _ _ _ hinj hnested _ _ _ hi')
      · split at h
        · cases h
        · split at h <;> cases h
      · cases h

/-- What `forallSelf` says of the address `a`, if it is about it. -/
theorem forallSelf_apply {any : Bool} {k : AccountAddress → Prop} {a : AccountAddress}
    (h : forallSelf any k) (ha : ¬(any = false ∧ a ≠ contractAddr)) : k a := by
  cases any
  · have : a = contractAddr := by simpa using ha
    exact this ▸ h
  · exact h a

/-- What `forallImmutables` says of the values of `cx`, if it is about them. -/
theorem forallImmutables_apply {any : Bool} {k : Storage → Prop} {cx : Counterexample}
    (h : forallImmutables any k) (hcx : ¬(any = false ∧ cx.immutables ≠ [])) :
    k cx.immutableWords := by
  cases any
  · have : cx.immutables = [] := by simpa using hcx
    unfold Counterexample.immutableWords
    rw [this]
    exact h
  · exact h _

/-- A `violated` verdict is right: the statement of `f` is false, under the collision freedom of
    keccak256 that `c`'s theorems assume. -/
theorem replay_violated {code : Ast.YulContract} {c : Checked} {f : FunSpec} {cx : Counterexample}
    {v : Violation} (h : replay code c f cx = .violated v)
    (hinj : MappingSlotsInjective (slotsOf c))
    (hmembers : ∀ w, c.membersHyp = some w → MemberSlotsInjective (slotsOf c) w)
    (hnested : NestedSlotsApart (slotsOf c) cx.candidates) :
    ¬ c.statementAnywhere code f := by
  intro hs
  have hnested : EntriesApart (slotsOf c) (spanOf c) cx.candidates := by
    refine ⟨hnested, ?_⟩
    unfold spanOf
    rcases hw : c.membersHyp with _ | w
    · intro _ _ _ _ _ i hi hi'
      exact absurd (Nat.lt_one_iff.1 hi) hi'
    · exact memberSlotsApart (hmembers w hw) _
  unfold replay at h
  dsimp only at h
  by_cases hfit : argsFit (f.params.map (·.type)) cx.args = true
  swap
  · simp [hfit] at h
  simp only [hfit, Bool.not_true, Bool.false_eq_true, ite_false] at h
  by_cases hreach : reaches f.entry cx = true
  swap
  · simp [hreach] at h
  simp only [hreach, Bool.not_true, Bool.false_eq_true, ite_false] at h
  by_cases hself : c.ownAddress = false ∧ cx.self ≠ contractAddr
  · simp [hself] at h
  rw [ite_eq_right hself] at h
  by_cases himm : c.hasImmutables = false ∧ cx.immutables ≠ []
  · simp [himm] at h
  rw [ite_eq_right himm] at h
  have hs := forallImmutables_apply (forallSelf_apply hs hself) himm
  by_cases hlen : cx.ghosts.length = c.ghosts.length
  swap
  · simp [hlen] at h
  simp only [hlen, ne_eq, not_true_eq_false, ite_false] at h
  have hs := forallGhosts_apply _ _ _ hlen (hs cx.storageBefore cx.caller cx.value)
  have hs := forallArgs_apply _ _ _ hfit hs
  rcases hslots : f.slots.truth? (slotsOf c) (spanOf c) cx.candidates cx.env with _ | _ | _ <;> simp only [hslots] at h
  · cases h
  · cases h
  have hs := assuming_apply (p := f.slots) (env := cx.env)
    ((Formula.truth?_sound _ _ _ hinj hnested _ _ _ hslots).2 rfl) hs
  rcases hinv : c.invariant.truth? (slotsOf c) (spanOf c) cx.candidates cx.env with _ | _ | _ <;> simp only [hinv] at h
  · cases h
  · cases h
  have hs := assuming_apply (p := c.invariant) (env := cx.env)
    ((Formula.truth?_sound _ _ _ hinj hnested _ _ _ hinv).2 rfl) hs
  rcases hreq : f.requires.truth? (slotsOf c) (spanOf c) cx.candidates cx.env with _ | _ | _ <;> simp only [hreq] at h
  · cases h
  · cases h
  have hs := assuming_apply (p := f.requires) (env := cx.env)
    ((Formula.truth?_sound _ _ _ hinj hnested _ _ _ hreq).2 rfl) hs
  have hs := forallCalls_apply hreach hs
  by_cases hfuel : ranOutOfFuel (run code f cx) = true
  · simp [hfuel] at h
  simp only [hfuel, Bool.false_eq_true, ite_false] at h
  rcases hrev : f.revertsIf.truth? (slotsOf c) (spanOf c) cx.candidates cx.env with _ | _ | _ <;> simp only [hrev] at h
  · cases h
  · obtain ⟨σ', hσ', hpost⟩ := hs.2 fun hr =>
      absurd ((Formula.truth?_sound _ _ _ hinj hnested _ _ _ hrev).1 hr) Bool.false_ne_true
    have hσ' : storageAfter (run code f cx) cx.self = some σ' := hσ'
    simp only [hσ'] at h
    rcases hret : f.returns with _ | ⟨t, ts⟩ <;> simp only [hret] at h hpost
    · exact ensuresVerdict_violated hinj hnested h hpost
    · obtain ⟨rs, hfit, hdata, hpost⟩ := (existsResults_iff _ _).1 hpost
      have hdata : returnData (run code f cx) = some (wordBytes (encodeArgs (t :: ts) rs)) := hdata
      split at h
      swap
      · cases h
      rename_i ht
      have ht : ∀ u ∈ t :: ts, u.WellFormed := by simpa only [List.all_eq_true, decide_eq_true_eq] using ht
      simp only [hdata, Option.bind_some, returnedValues?_encode _ _ ht hfit] at h
      exact ensuresVerdict_violated hinj hnested h hpost
  · have : callReverted (run code f cx) = true := hs.1 ((Formula.truth?_sound _ _ _ hinj hnested _ _ _ hrev).2 rfl)
    simp [this] at h

end Ratsol.Replay
