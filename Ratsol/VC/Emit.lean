import Ratsol.Spec.EmitLemmas
import Ratsol.VC.Event
import Ratsol.VC.Return

/-!
# The events of a call during symbolic execution

At the end of a path, the log is known: one entry for each event the path emitted (`logged_logSeries`),
whose data is still a piece of memory. `vc_simp` then goes through the `emits` clauses and the entries
together (`emitted_cons_cons`), and turns each argument into a condition on the word that the code wrote
for it (`isWord_num`, `isWord_scaled`, `isWord_signed`). What is left is arithmetic, or `False` if an event
is missing, is another one, or is one too many.

`Emitted`, `ExpectedEvent.Matches` and `ExpectedArg.IsWord` are not unfolded: inside them, `simp` would
rewrite the equations of words before the lemmas see them.
-/

namespace Ratsol.VC

open EvmYul Ratsol.Spec Ratsol.Yul

/-- A log entry with the data of `log0(p, n)` to `log4(p, n, …)`. A name of its own, so that `simp` does not
    read the data as one word or two before `matches_logEntry` reads the arguments. -/
def logEntry (o : AccountAddress) (ts : Array UInt256) (m : ByteArray) (p n : Nat) : LogEntry :=
  ⟨o, ts, m.readWithPadding p n⟩

/-- The log after an event. -/
theorem logged_logSeries (s : SharedState .Yul) (p n : UInt256) (ts : Array UInt256) :
    (loggedSubstate s p n ts).logSeries
      = s.substate.logSeries.push (logEntry s.executionEnv.codeOwner ts s.memory p.toNat n.toNat) :=
  rfl

/-- Reading or writing storage does not change the log. -/
theorem accessed_logSeries (s : Substate) (k : AccountAddress × UInt256) :
    (s.addAccessedStorageKey k).logSeries = s.logSeries := rfl

/-- The log at the start of a call. -/
theorem default_logSeries : (default : Substate).logSeries = #[] := rfl

theorem emitted_nil_nil (self : AccountAddress) : Emitted self [] [] = True := by simp [Emitted]

theorem emitted_nil_cons (self : AccountAddress) (l : LogEntry) (ls : List LogEntry) :
    Emitted self [] (l :: ls) = False := by simp [Emitted]

theorem emitted_cons_nil (self : AccountAddress) (e : ExpectedEvent) (es : List ExpectedEvent)
    [Decidable e.cond] :
    Emitted self (e :: es) [] = if e.cond then False else Emitted self es [] := by
  by_cases h : e.cond <;> simp [Emitted, h]

theorem emitted_cons_cons (self : AccountAddress) (e : ExpectedEvent) (es : List ExpectedEvent)
    (l : LogEntry) (ls : List LogEntry) [Decidable e.cond] :
    Emitted self (e :: es) (l :: ls)
      = if e.cond then e.Matches self l ∧ Emitted self es ls else Emitted self es (l :: ls) := by
  by_cases h : e.cond <;> simp [Emitted, h]

theorem matches_logEntry (e : ExpectedEvent) (self o : AccountAddress) (ts : Array UInt256)
    (m : ByteArray) (p n : Nat) (hn : n < 2 ^ 64) :
    e.Matches self (logEntry o ts m p n)
      = (o = self ∧ n = 32 * dataWords e.args ∧ TopicsHold e.topic e.args ts.toList m p) :=
  propext (matches_iff e self o ts m p n hn)

theorem dataWords_topic (B : Nat) (enc : Nat → Nat) (Q : Nat → Prop) (args : List ExpectedArg) :
    dataWords (⟨B, enc, true, Q⟩ :: args) = dataWords args := rfl

theorem dataWords_data (B : Nat) (enc : Nat → Nat) (Q : Nat → Prop) (args : List ExpectedArg) :
    dataWords (⟨B, enc, false, Q⟩ :: args) = dataWords args + 1 := rfl

theorem dataWords_nil : dataWords [] = 0 := rfl

theorem topicsHold_anonymous (args : List ExpectedArg) (ts : List UInt256) (m : ByteArray) (p : Nat) :
    TopicsHold none args ts m p = ArgsHold args ts m p := rfl

theorem topicsHold_nil (t : Nat) (args : List ExpectedArg) (m : ByteArray) (p : Nat) :
    TopicsHold (some t) args [] m p = False := rfl

theorem topicsHold_cons (t : Nat) (args : List ExpectedArg) (w : UInt256) (ts : List UInt256)
    (m : ByteArray) (p : Nat) :
    TopicsHold (some t) args (w :: ts) m p = (w = .ofNat t ∧ ArgsHold args ts m p) := rfl

theorem argsHold_nil (m : ByteArray) (p : Nat) : ArgsHold [] [] m p = True := by simp [ArgsHold]

theorem argsHold_nil_cons (t : UInt256) (ts : List UInt256) (m : ByteArray) (p : Nat) :
    ArgsHold [] (t :: ts) m p = False := by simp [ArgsHold]

theorem argsHold_topic_nil (B : Nat) (enc : Nat → Nat) (Q : Nat → Prop) (args : List ExpectedArg)
    (m : ByteArray) (p : Nat) : ArgsHold (⟨B, enc, true, Q⟩ :: args) [] m p = False := rfl

theorem argsHold_topic (B : Nat) (enc : Nat → Nat) (Q : Nat → Prop) (args : List ExpectedArg)
    (t : UInt256) (ts : List UInt256) (m : ByteArray) (p : Nat) :
    ArgsHold (⟨B, enc, true, Q⟩ :: args) (t :: ts) m p
      = (ExpectedArg.IsWord ⟨B, enc, true, Q⟩ t ∧ ArgsHold args ts m p) := rfl

theorem argsHold_data (B : Nat) (enc : Nat → Nat) (Q : Nat → Prop) (args : List ExpectedArg)
    (ts : List UInt256) (m : ByteArray) (p : Nat) :
    ArgsHold (⟨B, enc, false, Q⟩ :: args) ts m p
      = (ExpectedArg.IsWord ⟨B, enc, false, Q⟩ (wordAt m p) ∧ ArgsHold args ts m (p + 32)) := rfl

/-- `IsWord` as the statement about a returned word, for the lemmas of `vc_leaf`. -/
theorem isWord_eq (B : Nat) (enc : Nat → Nat) (i : Bool) (Q : Nat → Prop) (w : UInt256) :
    ExpectedArg.IsWord ⟨B, enc, i, Q⟩ w
      ↔ ∃ v, v < B ∧ w.toByteArray = (UInt256.ofNat (enc v)).toByteArray ∧ Q v := by
  simp only [ExpectedArg.IsWord, toByteArray_inj]

/-- The word of a `uintN`, an address or a `bool` is its value. -/
theorem isWord_num (B : Nat) (hB : B ≤ 2 ^ 256) (i : Bool) (Q : Nat → Prop) (w : UInt256) :
    ExpectedArg.IsWord ⟨B, fun v => v, i, Q⟩ w = (w.toNat < B ∧ Q w.toNat) :=
  propext ((isWord_eq ..).trans (exists_returned_word w B hB Q))

/-- The word of a `bytesN` is a multiple of its value. -/
theorem isWord_scaled (K B : Nat) (hK : 0 < K) (hB : K * B ≤ 2 ^ 256) (i : Bool) (Q : Nat → Prop)
    (w : UInt256) :
    ExpectedArg.IsWord ⟨B, fun v => K * v, i, Q⟩ w
      = (w.toNat % K = 0 ∧ w.toNat / K < B ∧ Q (w.toNat / K)) :=
  propext ((isWord_eq ..).trans (exists_returned_scaled_word w K B hK hB Q))

/-- The word of an `intN` is the sign extension of its value. -/
theorem isWord_signed (bits B : Nat) (hB : B = 2 ^ bits) (hbits : bits ≤ 256) (i : Bool) (Q : Nat → Prop)
    (w : UInt256) :
    ExpectedArg.IsWord ⟨B, fun v => Ratsol.Abi.signExtend bits v, i, Q⟩ w
      = (Ratsol.Abi.signExtend bits (w.toNat % B) = w.toNat ∧ Q (w.toNat % B)) :=
  propext ((isWord_eq ..).trans (exists_returned_signed_word w bits B hB hbits Q))

end Ratsol.VC
