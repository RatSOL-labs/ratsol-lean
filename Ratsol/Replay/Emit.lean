import Ratsol.Replay.Eval
import Ratsol.Spec.EmitLemmas

/-!
# The `emits` clauses on one call

`emittedTruth?` compares the log a call left with the `emits` clauses of its function, as `Emitted`
states it: `some b` if it can tell, and then `b` is right (`emittedTruth?_sound`). An argument's word gives
the only value it can stand for (`SolType.decode`), and the clause's formula is evaluated on that value.
-/

namespace Ratsol.Replay

open EvmYul Ratsol.Abi Ratsol.Layout Ratsol.Spec Ratsol.Yul

/-- A value of `t` is what its ABI word decodes to. -/
theorem decode_encode {t : SolType} (ht : t.WellFormed) {x : Nat} (hx : x < t.bound) :
    t.decode (UInt256.ofNat (t.encode x)).toNat = x := by
  rw [Ratsol.UInt256.toNat_ofNat]
  cases t with
  | uint bits =>
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) ht.2.1))
  | int bits =>
    have hle : 2 ^ bits ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) ht.2.1
    have hx : x < 2 ^ bits := hx
    show signExtend bits x % 2 ^ 256 % 2 ^ bits = x
    unfold signExtend
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 ht.2.1)]
    split
    · exact Nat.mod_eq_of_lt hx
    · obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 2 ht.2.1
      rw [show x + (2 ^ 256 - 2 ^ bits) = x + 2 ^ bits * (k - 1) by rw [Nat.mul_sub, ← hk, Nat.mul_one],
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  | fixedBytes size =>
    have hle : 2 ^ (8 * (32 - size)) * 2 ^ (8 * size) = 2 ^ 256 := by
      rw [← Nat.pow_add]
      exact congrArg (2 ^ ·) (by have := ht.2; omega)
    have hlt : 2 ^ (8 * (32 - size)) * x < 2 ^ 256 :=
      hle ▸ Nat.mul_lt_mul_of_pos_left hx (Nat.two_pow_pos _)
    show 2 ^ (8 * (32 - size)) * x % 2 ^ 256 / 2 ^ (8 * (32 - size)) = x
    rw [Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  | address => exact Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))
  | bool => exact Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))
  | mapping | struct => exact absurd hx (Nat.not_lt_zero _)

/-- Whether `w` is the word of the value the clause gives for the argument `a`. -/
def argTruth? (slots span : Nat) (cs : List Nat) (env : Env) (a : EmitArg) (w : UInt256) : Option Bool :=
  let v := a.type.decode w.toNat
  if a.type.WellFormed then
    if v < a.type.bound ∧ w = .ofNat (a.type.encode v) then
      a.value.truth? slots span cs { env with bound := v :: env.bound }
    else some false
  else none

/-- `ArgsHold` for the arguments `args`, the topics `ts` and the data `m` from `p`. -/
def argsTruth? (slots span : Nat) (cs : List Nat) (env : Env) :
    List EmitArg → List UInt256 → ByteArray → Nat → Option Bool
  | [], ts, _, _ => some ts.isEmpty
  | a :: args, ts, m, p =>
    if a.indexed then
      match ts with
      | [] => some false
      | t :: ts => and3 (argTruth? slots span cs env a t) (argsTruth? slots span cs env args ts m p)
    else and3 (argTruth? slots span cs env a (wordAt m p)) (argsTruth? slots span cs env args ts m (p + 32))

/-- Whether the log entry `l` is the event of the clause `e`. -/
def entryTruth? (slots span : Nat) (cs : List Nat) (env : Env) (e : EmitSpec) (l : LogEntry) :
    Option Bool :=
  if l.data.size < 2 ^ 64 then
    if l.address = env.self ∧ l.data.size = 32 * dataWords (e.expected env).args then
      match e.topic, l.topics.toList with
      | none, ts => argsTruth? slots span cs env e.args ts l.data 0
      | some _, [] => some false
      | some t, w :: ts =>
        if w = .ofNat t then argsTruth? slots span cs env e.args ts l.data 0 else some false
    else some false
  else none

/-- Whether the log `logs` consists of the events of the clauses, in order. -/
def emittedTruth? (slots span : Nat) (cs : List Nat) (env : Env) :
    List EmitSpec → List LogEntry → Option Bool
  | [], logs => some logs.isEmpty
  | e :: es, logs =>
    match e.cond.truth? slots span cs env with
    | none => none
    | some false => emittedTruth? slots span cs env es logs
    | some true =>
      match logs with
      | [] => some false
      | l :: logs => and3 (entryTruth? slots span cs env e l) (emittedTruth? slots span cs env es logs)

/-- All the bytes of `m`, read from its start. -/
theorem readWithPadding_self (m : ByteArray) (h : m.size < 2 ^ 64) :
    m.readWithPadding 0 m.size = m := by
  apply ByteArray.ext
  rw [← Array.toList_inj, readWithPadding_toList _ _ _ h]
  apply List.ext_getElem?
  intro i
  have hl : m.data.toList.length = m.size := Array.length_toList
  by_cases hi : i < m.size
  · simp [byteAt, hi]
  · simp [hi]

theorem and3_sound {a b : Option Bool} {p q : Prop} {r : Bool} (h : and3 a b = some r)
    (ha : ∀ x, a = some x → (p ↔ x = true)) (hb : ∀ x, b = some x → (q ↔ x = true)) :
    p ∧ q ↔ r = true := by
  rcases and3_eq_some h with ⟨rfl, hp | hq⟩ | ⟨rfl, hp, hq⟩
  · simp [ha _ hp]
  · simp [hb _ hq]
  · simp [ha _ hp, hb _ hq]

section Sound

variable {slots span : Nat} {cs : List Nat} (hinj : MappingSlotsInjective slots)
  (hnested : EntriesApart slots span cs)
include hinj hnested

/-- An argument of a clause on the call `env`, as `EmitSpec.expected` has it. -/
abbrev expectedArg (env : Env) (a : EmitArg) : ExpectedArg :=
  { bound := a.type.bound
    encode := fun v => a.type.encode v
    indexed := a.indexed
    holds := fun v => a.value.holds { env with bound := v :: env.bound } }

theorem argTruth?_sound (env : Env) (a : EmitArg) (w : UInt256) (b : Bool)
    (h : argTruth? slots span cs env a w = some b) : (expectedArg env a).IsWord w ↔ b = true := by
  unfold argTruth? at h
  dsimp only at h
  split at h
  swap
  · cases h
  rename_i ht
  split at h
  · rename_i hw
    rw [← Formula.truth?_sound slots span cs hinj hnested _ _ _ h]
    constructor
    · rintro ⟨v, hv, rfl, hq⟩
      rwa [decode_encode ht hv]
    · exact fun hq => ⟨_, hw.1, hw.2, hq⟩
  · rename_i hw
    cases h
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨v, hv, rfl, -⟩
    exact hw (by rw [decode_encode ht hv]; exact ⟨hv, rfl⟩)

theorem argsTruth?_sound (env : Env) : ∀ (args : List EmitArg) (ts : List UInt256) (m : ByteArray)
    (p : Nat) (b : Bool), argsTruth? slots span cs env args ts m p = some b →
    (ArgsHold (args.map (expectedArg env)) ts m p ↔ b = true)
  | [], ts, m, p, b, h => by
    simp only [argsTruth?, Option.some.injEq] at h
    subst h
    simp [ArgsHold]
  | a :: args, ts, m, p, b, h => by
    simp only [argsTruth?] at h
    simp only [List.map_cons, ArgsHold]
    split at h
    · rename_i hi
      rw [ite_eq_left hi]
      rcases ts with _ | ⟨t, ts⟩
      · cases h; simp
      · exact and3_sound h (argTruth?_sound hinj hnested env a t)
          (argsTruth?_sound env args ts m p)
    · rename_i hi
      rw [ite_eq_right hi]
      exact and3_sound h (argTruth?_sound hinj hnested env a _)
        (argsTruth?_sound env args ts m (p + 32))

theorem entryTruth?_sound (env : Env) (e : EmitSpec) (l : LogEntry) (b : Bool)
    (h : entryTruth? slots span cs env e l = some b) :
    (e.expected env).Matches env.self l ↔ b = true := by
  unfold entryTruth? at h
  split at h
  swap
  · cases h
  rename_i hsize
  have hl : l = ⟨l.address, l.topics, l.data.readWithPadding 0 l.data.size⟩ := by
    rw [readWithPadding_self _ hsize]
  rw [hl, matches_iff _ _ _ _ _ _ _ hsize, ← and_assoc]
  split at h
  · rename_i hw
    rw [and_iff_right hw]
    have hargs := argsTruth?_sound hinj hnested env e.args
    unfold TopicsHold
    simp only [EmitSpec.expected]
    rcases ht : e.topic with _ | t <;> rcases hts : l.topics.toList with _ | ⟨w, ts⟩ <;>
      simp only [ht, hts] at h ⊢
    · exact hargs _ _ _ _ h
    · exact hargs _ _ _ _ h
    · cases h; simp
    · split at h
      · rename_i hw
        rw [and_iff_right hw]
        exact hargs _ _ _ _ h
      · rename_i hw
        cases h; simp [hw]
  · rename_i hw
    cases h
    simp only [Bool.false_eq_true, iff_false]
    exact fun h => hw h.1

theorem emittedTruth?_sound (env : Env) : ∀ (es : List EmitSpec) (logs : List LogEntry) (b : Bool),
    emittedTruth? slots span cs env es logs = some b →
    (Emitted env.self (es.map (·.expected env)) logs ↔ b = true)
  | [], logs, b, h => by
    simp only [emittedTruth?, Option.some.injEq] at h
    subst h
    simp [Emitted]
  | e :: es, logs, b, h => by
    simp only [emittedTruth?] at h
    have hcond := Formula.truth?_sound slots span cs hinj hnested e.cond env
    simp only [List.map_cons, Emitted]
    have hc : (e.expected env).cond = e.cond.holds env := rfl
    rw [hc]
    split at h
    · cases h
    · rename_i hf
      rw [ite_eq_right (by simp [hcond _ hf])]
      exact emittedTruth?_sound env es logs b h
    · rename_i ht
      rw [ite_eq_left ((hcond _ ht).2 rfl)]
      rcases logs with _ | ⟨l, logs⟩
      · cases h; simp
      · exact and3_sound h (entryTruth?_sound hinj hnested env e l)
          (emittedTruth?_sound env es logs)

end Sound

end Ratsol.Replay
