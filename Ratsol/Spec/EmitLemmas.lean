import Ratsol.Spec.Emit
import Ratsol.VC.Return

/-!
# An event's arguments, one by one

`ExpectedEvent.Matches` asks for the words of all the arguments at once. When the entry is known, its
topics and its data give each word, and what is left is one condition for each argument (`ArgsHold`).
`matches_iff` says so for data read from memory, as `log0` to `log4` read it. `vc_simp` uses it for the
memory of a call it executes, and the replay for the data of an entry as it is.
-/

namespace Ratsol.Spec

open EvmYul Ratsol.Yul

/-- The words of the arguments `args` are allowed: those of the `indexed` ones are the topics `ts`, and the
    others are in the memory `m`, one after the other from `p`. -/
def ArgsHold : List ExpectedArg → List UInt256 → ByteArray → Nat → Prop
  | [], ts, _, _ => ts = []
  | a :: args, ts, m, p =>
    if a.indexed then
      match ts with
      | [] => False
      | t :: ts => a.IsWord t ∧ ArgsHold args ts m p
    else a.IsWord (wordAt m p) ∧ ArgsHold args ts m (p + 32)

/-- The number of arguments in the data. -/
def dataWords : List ExpectedArg → Nat
  | [] => 0
  | a :: args => if a.indexed then dataWords args else dataWords args + 1

/-- The topics of an entry: the event's, if it has one, and then those of `ArgsHold`. -/
def TopicsHold (topic : Option Nat) (args : List ExpectedArg) (ts : List UInt256) (m : ByteArray)
    (p : Nat) : Prop :=
  match topic, ts with
  | none, ts => ArgsHold args ts m p
  | some _, [] => False
  | some t, w :: ts => w = .ofNat t ∧ ArgsHold args ts m p

theorem size_readWithPadding (m : ByteArray) (p n : Nat) (h : n < 2 ^ 64) :
    (m.readWithPadding p n).size = n := by
  have := congrArg List.length (readWithPadding_toList m p n h)
  rwa [List.length_map, List.length_range, Array.length_toList] at this

theorem argsHold_iff (m : ByteArray) : ∀ (args : List ExpectedArg) (ts : List UInt256) (p n : Nat),
    n < 2 ^ 64 →
    ((∃ ws, AreWords args ws ∧ ts = wordsWhere true args ws ∧
        m.readWithPadding p n = dataBytes (wordsWhere false args ws)) ↔
      n = 32 * dataWords args ∧ ArgsHold args ts m p)
  | [], ts, p, n, hn => by
    have hs := size_readWithPadding m p n hn
    constructor
    · rintro ⟨_ | _, hw, ht, hd⟩
      · rw [hd] at hs
        exact ⟨hs.symm, ht⟩
      · exact hw.elim
    · rintro ⟨h, ht⟩
      refine ⟨[], trivial, ht, ?_⟩
      have h0 : n = 0 := h
      subst h0
      exact ByteArray.ext (Array.eq_empty_of_size_eq_zero hs)
  | a :: args, ts, p, n, hn => by
    by_cases ha : a.indexed = true
    · have ih := fun ts => argsHold_iff m args ts p n hn
      simp only [ArgsHold, dataWords, ha, ite_true]
      constructor
      · rintro ⟨_ | ⟨w, ws⟩, hw, ht, hd⟩
        · exact hw.elim
        · simp only [wordsWhere, ha, ite_true, Bool.true_eq_false, ite_false] at ht hd
          subst ht
          have := (ih _).1 ⟨ws, hw.2, rfl, hd⟩
          exact ⟨this.1, hw.1, this.2⟩
      · rintro ⟨h, ht⟩
        rcases ts with _ | ⟨t, ts⟩
        · exact ht.elim
        · obtain ⟨ws, hw, ht', hd⟩ := (ih ts).2 ⟨h, ht.2⟩
          refine ⟨t :: ws, ⟨ht.1, hw⟩, ?_, ?_⟩
          · simp only [wordsWhere, ha, ite_true, ← ht']
          · simp only [wordsWhere, ha, Bool.true_eq_false, ite_false, hd]
    · have ha : a.indexed = false := by simpa using ha
      simp only [ArgsHold, dataWords, ha, Bool.false_eq_true, ite_false]
      have hsplit (h : 32 ≤ n) : m.readWithPadding p n
          = (wordAt m p).toByteArray ++ m.readWithPadding (p + 32) (n - 32) := by
        rw [← readWithPadding_word, ← Ratsol.VC.readWithPadding_add _ _ _ _ (by omega)]
        congr 1; omega
      constructor
      · rintro ⟨_ | ⟨w, ws⟩, hw, ht, hd⟩
        · exact hw.elim
        · simp only [wordsWhere, ha, ite_true, Bool.false_eq_true, ite_false, dataBytes] at ht hd
          have hle : 32 ≤ n := by
            have := congrArg ByteArray.size hd
            rw [size_readWithPadding m p n hn, ByteArray.size_append, size_toByteArray] at this
            omega
          rw [hsplit hle, Ratsol.VC.word_append_inj, toByteArray_inj] at hd
          have := (argsHold_iff m args ts (p + 32) (n - 32) (by omega)).1 ⟨ws, hw.2, ht, hd.2⟩
          exact ⟨by omega, hd.1 ▸ hw.1, this.2⟩
      · rintro ⟨h, hw, ht⟩
        obtain ⟨ws, hws, ht', hd⟩ :=
          (argsHold_iff m args ts (p + 32) (n - 32) (by omega)).2 ⟨by omega, ht⟩
        refine ⟨wordAt m p :: ws, ⟨hw, hws⟩, ?_, ?_⟩
        · simp only [wordsWhere, ha, Bool.false_eq_true, ite_false, ← ht']
        · simp only [wordsWhere, ha, ite_true, dataBytes, hsplit (by omega), hd]

/-- An entry with data read from memory is the event `e` when the contract emitted it, the data has a
    word for each argument that is not `indexed`, and every argument's word is allowed. -/
theorem matches_iff (e : ExpectedEvent) (self o : AccountAddress) (ts : Array UInt256) (m : ByteArray)
    (p n : Nat) (hn : n < 2 ^ 64) :
    e.Matches self ⟨o, ts, m.readWithPadding p n⟩ ↔
      o = self ∧ n = 32 * dataWords e.args ∧ TopicsHold e.topic e.args ts.toList m p := by
  unfold ExpectedEvent.Matches TopicsHold
  have h := argsHold_iff m e.args
  rcases e.topic with _ | t
  · simp only [Option.map_none, Option.toList_none, List.nil_append]
    rw [← h _ _ _ hn]
    constructor
    · rintro ⟨ws, hw, ho, ht, hd⟩; exact ⟨ho, ws, hw, ht, hd⟩
    · rintro ⟨ho, ws, hw, ht, hd⟩; exact ⟨ws, hw, ho, ht, hd⟩
  · simp only [Option.map_some, Option.toList_some, List.singleton_append]
    rcases ts.toList with _ | ⟨w, ts⟩
    · simp
    · dsimp only
      constructor
      · rintro ⟨ws, hw, ho, ht, hd⟩
        obtain ⟨ht, ht'⟩ := List.cons.inj ht
        have := (h ts p n hn).1 ⟨ws, hw, ht', hd⟩
        exact ⟨ho, this.1, ht, this.2⟩
      · rintro ⟨ho, hs, ht, ha⟩
        obtain ⟨ws, hw, ht', hd⟩ := (h ts p n hn).2 ⟨hs, ha⟩
        exact ⟨ws, hw, ho, by rw [ht, ht'], hd⟩

end Ratsol.Spec
