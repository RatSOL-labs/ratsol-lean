import Ratsol.Replay.Eval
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
  counterexample, `Ratsol.Replay.Eval`);
- `notACall`: the statement is not about this call: an argument is not a value of its type, or
  `requires` does not hold.

`replay_violated` proves that a `violated` verdict is right: the statement is false. So a
counterexample replay confirms needs no trust in how it was found (by a solver, by hand). What is
trusted is that `replay` computed its verdict correctly: it runs as compiled code, keccak256
included, not in the kernel.

The storage of a counterexample is given by the places a specification names (`Place`): a slot, or
the entry of a mapping for a key, whose slot is computed with keccak256 as the semantics computes it
(`mappingSlot`). Every other slot holds 0.

For a contract with a mapping, the theorem `ratsol verify` proves assumes `MappingSlotsInjective n`
(`Ratsol.Spec.Checked.statement`): collision freedom of keccak256 on the slots of the mappings. A
counterexample refutes `f.statement` itself, so it refutes the theorem as long as that hypothesis
holds, which it is believed to.
-/

namespace Ratsol.Replay

open EvmYul EvmYul.Yul Ratsol.Abi Ratsol.Layout Ratsol.Spec Ratsol.Yul

/-- A place in storage, as a specification names it. -/
inductive Place where
  /-- The slot `n`. -/
  | slot (n : Nat)
  /-- The entry for `key` of the mapping at slot `p`. -/
  | entry (p key : Nat)
  deriving DecidableEq, Repr

/-- The slot a place is at. -/
def Place.key : Place → UInt256
  | .slot n => .ofNat n
  | .entry p key => mappingSlot (.ofNat p) (.ofNat key)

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

/-- The storage before the call. A word of 0 is no entry, as `sstore` leaves it. -/
def Counterexample.storageBefore (cx : Counterexample) : Storage :=
  cx.storage.foldl (init := ∅) fun σ (p, v) =>
    if v % 2 ^ 256 = 0 then σ.erase p.key else σ.insert p.key (.ofNat v)

/-- The values `forall` tries: the caller, the arguments, the keys of the mapping entries and the
    witnesses. -/
def Counterexample.candidates (cx : Counterexample) : List Nat :=
  let keys := cx.storage.filterMap fun
    | (.entry _ k, _) => some k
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
  if (uInt256OfByteArray d).toNat < t.bound ∧
      (UInt256.ofNat (uInt256OfByteArray d).toNat).toByteArray.data = d.data then
    some (uInt256OfByteArray d).toNat
  else none

/-- How a call fails the statement of its function. -/
inductive Violation where
  /-- `reverts_if` holds, but the call did not revert. -/
  | notReverted
  /-- `reverts_if` does not hold, but the call reverted, with this revert data. -/
  | reverted (data : ByteArray)
  /-- `reverts_if` does not hold, and the call failed in another way (an exception other than
      `revert`, or it ran out of fuel). -/
  | failed
  /-- `reverts_if` does not hold, and the call did not return a value of the function's type. -/
  | badReturn
  /-- `reverts_if` does not hold, and `ensures` does not hold after the call. -/
  | ensuresFails

inductive Verdict where
  | violated (v : Violation)
  | holds
  | unknown (why : String)
  | notACall (why : String)

/-- Runs the call of `cx` to `f` on `code`, as `f`'s statement does. -/
def run (code : Ast.YulContract) (f : FunSpec) (cx : Counterexample) :
    Except Yul.Exception (Yul.State × List Literal) :=
  call code cx.storageBefore cx.caller cx.value f.selector cx.args

/-- The call of `cx` as a specification's expressions see it, before the call. -/
def Counterexample.env (cx : Counterexample) : Env :=
  ⟨cx.storageBefore, cx.storageBefore, cx.caller, cx.value, cx.args, [], 0, []⟩

/-- The verdict on a call that did not revert, ended with storage `σ'` and returned `res`: whether
    `ensures` holds. -/
def ensuresVerdict (f : FunSpec) (cx : Counterexample) (σ' : Storage) (res : Nat) : Verdict :=
  match f.ensures.truth? cx.candidates { cx.env with post := σ', result := res } with
  | some true => .holds
  | some false => .violated .ensuresFails
  | none => .unknown "ensures cannot be evaluated on this call"

/-- Runs the call of `cx` to `f` on `code` and judges it against `f`'s statement. -/
def replay (code : Ast.YulContract) (f : FunSpec) (cx : Counterexample) : Verdict :=
  if !argsFit (f.params.map (·.type)) cx.args then
    .notACall "the arguments are not values of the parameters' types"
  else
    match f.requires.truth? cx.candidates cx.env with
    | some false => .notACall "requires does not hold"
    | none => .unknown "requires cannot be evaluated on this call"
    | some true =>
      match f.revertsIf.truth? cx.candidates cx.env with
      | none => .unknown "reverts_if cannot be evaluated on this call"
      | some true => if callReverted (run code f cx) then .holds else .violated .notReverted
      | some false =>
        match storageAfter (run code f cx) with
        | none => match revertData (run code f cx) with
          | some d => .violated (.reverted d)
          | none => .violated .failed
        | some σ' =>
          match f.returns with
          | none => ensuresVerdict f cx σ' 0
          | some t =>
            if t.bound ≤ 2 ^ 256 then
              match (returnData (run code f cx)).bind (returnedValue? t) with
              | none => .violated .badReturn
              | some res => ensuresVerdict f cx σ' res
            else .unknown "the return type has more than 2 ^ 256 values"

theorem returnedValue?_eq_some {t : SolType} {d : ByteArray} {w : Nat}
    (h : returnedValue? t d = some w) : w < 2 ^ 256 ∧ (UInt256.ofNat w).toByteArray = d := by
  unfold returnedValue? at h
  split at h
  · rename_i hw
    cases h
    exact ⟨UInt256.toNat_lt _, ByteArray.ext hw.2⟩
  · cases h

theorem returnedValue?_eq_none {t : SolType} {d : ByteArray} (h : returnedValue? t d = none)
    (res : Nat) (hres : res < t.bound) : (UInt256.ofNat res).toByteArray ≠ d := by
  intro hd
  subst hd
  have hle : (UInt256.ofNat res).toNat ≤ res := by
    rw [Ratsol.UInt256.toNat_ofNat]; exact Nat.mod_le _ _
  have hb : (UInt256.ofNat (UInt256.ofNat res).toNat).toByteArray.data
      = (UInt256.ofNat res).toByteArray.data := by rw [Ratsol.UInt256.ofNat_toNat]
  unfold returnedValue? at h
  rw [uInt256OfByteArray_toByteArray] at h
  split at h
  · cases h
  · rename_i hn
    exact hn ⟨by omega, hb⟩

theorem ensuresVerdict_violated {f : FunSpec} {cx : Counterexample} {σ' : Storage} {res : Nat}
    {v : Violation} (h : ensuresVerdict f cx σ' res = .violated v) :
    ¬ f.ensures.holds { cx.env with post := σ', result := res } := by
  unfold ensuresVerdict at h
  split at h
  · cases h
  · rename_i he
    simpa using Formula.truth?_sound _ _ _ _ he
  · cases h

/-- A `violated` verdict is right: the statement of `f` is false. -/
theorem replay_violated {code : Ast.YulContract} {f : FunSpec} {cx : Counterexample} {v : Violation}
    (h : replay code f cx = .violated v) : ¬ f.statement code := by
  intro hs
  unfold replay at h
  by_cases hfit : argsFit (f.params.map (·.type)) cx.args = true
  swap
  · simp [hfit] at h
  simp only [hfit, Bool.not_true, Bool.false_eq_true, ite_false] at h
  have hs := forallArgs_apply _ _ _ hfit (hs cx.storageBefore cx.caller cx.value)
  rcases hreq : f.requires.truth? cx.candidates cx.env with _ | _ | _ <;> simp only [hreq] at h
  · cases h
  · cases h
  have hs := assuming_apply (p := f.requires) (env := cx.env)
    ((Formula.truth?_sound _ _ _ _ hreq).2 rfl) hs
  rcases hrev : f.revertsIf.truth? cx.candidates cx.env with _ | _ | _ <;> simp only [hrev] at h
  · cases h
  · obtain ⟨σ', hσ', hpost⟩ := hs.2 fun hr =>
      absurd ((Formula.truth?_sound _ _ _ _ hrev).1 hr) Bool.false_ne_true
    have hσ' : storageAfter (run code f cx) = some σ' := hσ'
    simp only [hσ'] at h
    rcases hret : f.returns with _ | t <;> simp only [hret] at h hpost
    · exact ensuresVerdict_violated h hpost
    · obtain ⟨res', hres', hdata, hpost⟩ := hpost
      have hdata : returnData (run code f cx) = some (UInt256.ofNat res').toByteArray := hdata
      split at h
      swap
      · cases h
      simp only [hdata, Option.bind_some] at h
      rcases hv : returnedValue? t (UInt256.ofNat res').toByteArray with _ | res <;>
        simp only [hv] at h
      · exact returnedValue?_eq_none hv res' hres' rfl
      · obtain ⟨hlt, hbytes⟩ := returnedValue?_eq_some hv
        have : res = res' := by
          have h1 := Ratsol.Yul.toByteArray_inj.1 hbytes
          have h2 := congrArg UInt256.toNat h1
          rw [Ratsol.UInt256.toNat_ofNat, Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt hlt,
            Nat.mod_eq_of_lt (by omega)] at h2
          exact h2
        subst this
        exact ensuresVerdict_violated h hpost
  · have : callReverted (run code f cx) = true := hs.1 ((Formula.truth?_sound _ _ _ _ hrev).2 rfl)
    simp [this] at h

end Ratsol.Replay
