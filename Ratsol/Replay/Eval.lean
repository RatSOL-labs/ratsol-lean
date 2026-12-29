import Ratsol.Replay.Sum

/-!
# A specification on one concrete call

`Ratsol.Spec.Term.eval` and `Ratsol.Spec.Formula.holds` give the meaning of a specification
expression about a call: an integer and a proposition. When the call is concrete (the storage before
and after it, the caller, the value, the arguments and the return value are known), that meaning can
mostly be computed. `Term.value?` and `Formula.truth?` compute it, and `Term.value?_sound` and
`Formula.truth?_sound` prove that what they compute is the meaning: a `false` from `truth?` means
the proposition does not hold.

`sum(m)` is a sum over every address. It is computed from the slots the storage holds, if each is
a static slot or the entry of a mapping for one of the `candidates` (`Ratsol.Replay.sumOver?`), and
its value is right under `MappingSlotsInjective slots`, the collision freedom of keccak256 the
theorems assume, and `EntriesApart slots span candidates`, the same for the entries `m[a][b]` with keys
among the candidates and for the slots of structs in mappings, at most `span` each: so are the values
and truths that depend on it, and `Term.value?_sound` and `Formula.truth?_sound` take these hypotheses. That the slot of such an entry is `apart` from the slots
of every address is assumed in the same way, and unknown for other keys. What cannot be computed is a sum over a storage with
another slot, a power too large to write down (`powerFits`), and `forall (T x) body` over a type with many values, such as an address or a
`uint256`: not every value can be tried. `truth?` tries the values in `candidates` that are values
of `T` (for a counterexample: the caller, the arguments, a value a solver found). If the body is
false for one of them, the `forall` is false; otherwise its truth is not known (`none`). Over a type
with at most 256 values (`bool`, `uint8`) every value is tried, and the answer is exact.

An unknown truth spreads as in three-valued logic: `false && p` is `false` and `true || p` is `true`
whatever `p` is, other connectives with an unknown side are unknown, and so is `c ? a : b` with an
unknown `c`.
-/

namespace Ratsol.Replay

open EvmYul Ratsol.Layout Ratsol.Spec

/-- Types with at most this many values have every value tried by `forall`. -/
def exhaustiveBound : Nat := 256

/-- Conjunction of two truths that may be unknown. -/
def and3 : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- Disjunction of two truths that may be unknown. -/
def or3 : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

theorem and3_eq_some {a b : Option Bool} {r : Bool} (h : and3 a b = some r) :
    (r = false ∧ (a = some false ∨ b = some false)) ∨
      (r = true ∧ a = some true ∧ b = some true) := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp_all [and3]

theorem or3_eq_some {a b : Option Bool} {r : Bool} (h : or3 a b = some r) :
    (r = true ∧ (a = some true ∨ b = some true)) ∨
      (r = false ∧ a = some false ∧ b = some false) := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp_all [or3]

/-- The values `forall` tries below `n`: all of them for a small `n`, the candidates otherwise. -/
def tried (candidates : List Nat) (n : Nat) : List Nat :=
  if n ≤ exhaustiveBound then List.range n else candidates.filter (· < n)

theorem lt_of_mem_tried {cs : List Nat} {n x : Nat} (h : x ∈ tried cs n) : x < n := by
  unfold tried at h
  split at h
  · exact List.mem_range.1 h
  · exact (of_decide_eq_true (List.mem_filter.1 h).2)

end Ratsol.Replay

namespace Ratsol.Spec

open EvmYul Ratsol.Layout Ratsol.Replay

mutual
/-- The value of `t` on the call `env`, if it can be computed. -/
def Term.value? (slots span : Nat) (candidates : List Nat) (env : Env) : Term → Option Int
  | .lit n => some n
  | .sender => some env.caller.val
  | .value => some env.value.toNat
  | .param i => some (env.args.getD i 0)
  | .bound i => some (env.bound.getD i 0)
  | .result i => some (env.results.getD i 0)
  | .word old p => some (slotWord (env.storage old) (.ofNat p))
  | .field old f => some (f.get (slotWord (env.storage old) (.ofNat f.slot)))
  | .entry old p k => match k.value? slots span candidates env with
    | some v => some (slotWord (env.storage old) (mappingSlot (.ofNat p) (.ofNat v.toNat)))
    | none => none
  | .nested old p a b => match a.value? slots span candidates env, b.value? slots span candidates env with
    | some x, some y => some (slotWord (env.storage old)
        (mappingSlot (mappingSlot (.ofNat p) (.ofNat x.toNat)) (.ofNat y.toNat)))
    | _, _ => none
  | .member old p k i => match k.value? slots span candidates env with
    | some v => some (slotWord (env.storage old) (memberSlot (.ofNat p) (.ofNat v.toNat) i))
    | none => none
  | .memberField old p k f => match k.value? slots span candidates env with
    | some v => some (f.get (slotWord (env.storage old) (memberSlot (.ofNat p) (.ofNat v.toNat) f.slot)))
    | none => none
  | .sum old p => (sumOver? slots span candidates (env.storage old) p).map Int.ofNat
  | .ghost i => some (env.ghosts.getD i 0)
  | .self => some env.self.val
  | .immutable n => some (slotWord env.immutables (.ofNat n))
  | .immutableField f => some (f.get (slotWord env.immutables (.ofNat f.slot)))
  | .signed bits t => match t.value? slots span candidates env with
    | some v => some (Ratsol.Math.signedValue bits v.toNat)
    | none => none
  | .add a b => match a.value? slots span candidates env, b.value? slots span candidates env with
    | some x, some y => some (x + y)
    | _, _ => none
  | .sub a b => match a.value? slots span candidates env, b.value? slots span candidates env with
    | some x, some y => some (x - y)
    | _, _ => none
  | .mul a b => match a.value? slots span candidates env, b.value? slots span candidates env with
    | some x, some y => some (x * y)
    | _, _ => none
  | .div a b => match a.value? slots span candidates env, b.value? slots span candidates env with
    | some x, some y => some (x.tdiv y)
    | _, _ => none
  | .mod a b => match a.value? slots span candidates env, b.value? slots span candidates env with
    | some x, some y => some (x.tmod y)
    | _, _ => none
  -- a power that would take too long to write down is not computed
  | .pow a b => match a.value? slots span candidates env, b.value? slots span candidates env with
    | some x, some y => if powerFits x y.toNat then some (x ^ y.toNat) else none
    | _, _ => none
  | .ite c a b => match c.truth? slots span candidates env with
    | some true => a.value? slots span candidates env
    | some false => b.value? slots span candidates env
    | none => none

/-- Whether `p` holds on the call `env`, if that can be computed. -/
def Formula.truth? (slots span : Nat) (candidates : List Nat) (env : Env) : Formula → Option Bool
  | .tt => some true
  | .ff => some false
  | .isTrue t => match t.value? slots span candidates env with
    | some x => some (decide (x ≠ 0))
    | none => none
  | .eq a b => match a.value? slots span candidates env, b.value? slots span candidates env with
    | some x, some y => some (decide (x = y))
    | _, _ => none
  | .lt a b => match a.value? slots span candidates env, b.value? slots span candidates env with
    | some x, some y => some (decide (x < y))
    | _, _ => none
  | .le a b => match a.value? slots span candidates env, b.value? slots span candidates env with
    | some x, some y => some (decide (x ≤ y))
    | _, _ => none
  | .not p => match p.truth? slots span candidates env with
    | some b => some !b
    | none => none
  | .and p q => and3 (p.truth? slots span candidates env) (q.truth? slots span candidates env)
  | .or p q => or3 (p.truth? slots span candidates env) (q.truth? slots span candidates env)
  | .imp p q => or3 ((p.truth? slots span candidates env).map (!·)) (q.truth? slots span candidates env)
  | .iff p q => match p.truth? slots span candidates env, q.truth? slots span candidates env with
    | some x, some y => some (x == y)
    | _, _ => none
  | .all n body =>
    let rs := (tried candidates n).map fun x =>
      body.truth? slots span candidates { env with bound := x :: env.bound }
    if rs.any (· == some false) then some false
    else if n ≤ exhaustiveBound ∧ rs.all (· == some true) then some true
    else none
  | .apart n p a b => match a.value? slots span candidates env, b.value? slots span candidates env with
    | some x, some y =>
      if n = slots ∧ p < slots ∧ x.toNat ∈ candidates ∧ y.toNat ∈ candidates ∧
        x.toNat < 2 ^ 160 ∧ y.toNat < 2 ^ 160 then some true else none
    | _, _ => none
  | .distinct p a b q c d =>
    match a.value? slots span candidates env, b.value? slots span candidates env,
      c.value? slots span candidates env, d.value? slots span candidates env with
    | some x, some y, some z, some w => some (decide
        (mappingSlot (mappingSlot (.ofNat p) (.ofNat x.toNat)) (.ofNat y.toNat)
            = mappingSlot (mappingSlot (.ofNat q) (.ofNat z.toNat)) (.ofNat w.toNat) →
          p = q ∧ x.toNat = z.toNat ∧ y.toNat = w.toNat))
    | _, _, _, _ => none
end

mutual
/-- A value `value?` computes is the value of the term. -/
theorem Term.value?_sound (slots span : Nat) (cs : List Nat) (hinj : MappingSlotsInjective slots)
    (hnested : EntriesApart slots span cs) :
    (t : Term) → ∀ (env : Env) (v : Int), t.value? slots span cs env = some v → t.eval env = v
  | .lit _, _, _, h | .sender, _, _, h | .value, _, _, h | .param _, _, _, h | .bound _, _, _, h
  | .result _, _, _, h | .word _ _, _, _, h | .field _ _, _, _, h | .ghost _, _, _, h
  | .self, _, _, h | .immutable _, _, _, h | .immutableField _, _, _, h => by
    simp only [Term.value?, Option.some.injEq] at h
    rw [← h]
    rfl
  | .sum old p, env, v, h => by
    simp only [Term.value?] at h
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [Term.eval, sumOver?_sound hinj hnested hs]
  | .entry old p k, env, v, h | .member old p k _, env, v, h | .memberField old p k _, env, v, h => by
    simp only [Term.value?] at h
    split at h
    · rename_i x hx
      simp only [Option.some.injEq] at h
      simp [Term.eval, Term.value?_sound slots span cs hinj hnested k env x hx, h]
    · cases h
  | .nested old p a b, env, v, h => by
    simp only [Term.value?] at h
    split at h
    · rename_i x y hx hy
      simp only [Option.some.injEq] at h
      simp [Term.eval, Term.value?_sound slots span cs hinj hnested a env x hx,
        Term.value?_sound slots span cs hinj hnested b env y hy, h]
    · cases h
  | .signed bits t, env, v, h => by
    simp only [Term.value?] at h
    split at h
    · rename_i x hx
      simp only [Option.some.injEq] at h
      simp [Term.eval, Term.value?_sound slots span cs hinj hnested t env x hx, h]
    · cases h
  | .add a b, env, v, h | .sub a b, env, v, h | .mul a b, env, v, h
  | .div a b, env, v, h | .mod a b, env, v, h => by
    simp only [Term.value?] at h
    split at h
    · rename_i x y hx hy
      simp only [Option.some.injEq] at h
      simp [Term.eval, Term.value?_sound slots span cs hinj hnested a env x hx, Term.value?_sound slots span cs hinj hnested b env y hy, h]
    · cases h
  | .pow a b, env, v, h => by
    simp only [Term.value?] at h
    split at h
    · rename_i x y hx hy
      split at h
      · simp only [Option.some.injEq] at h
        simp [Term.eval, Term.value?_sound slots span cs hinj hnested a env x hx, Term.value?_sound slots span cs hinj hnested b env y hy, h]
      · cases h
    · cases h
  | .ite c a b, env, v, h => by
    simp only [Term.value?] at h
    split at h
    · rename_i hc
      have hc := (Formula.truth?_sound slots span cs hinj hnested c env true hc).2 rfl
      simp [Term.eval, cond_pos hc, Term.value?_sound slots span cs hinj hnested a env v h]
    · rename_i hc
      have hc : ¬c.holds env := by simpa using Formula.truth?_sound slots span cs hinj hnested c env false hc
      simp [Term.eval, cond_neg hc, Term.value?_sound slots span cs hinj hnested b env v h]
    · cases h

/-- A truth `truth?` computes is the truth of the formula. -/
theorem Formula.truth?_sound (slots span : Nat) (cs : List Nat) (hinj : MappingSlotsInjective slots)
    (hnested : EntriesApart slots span cs) :
    (p : Formula) → ∀ (env : Env) (b : Bool),
      p.truth? slots span cs env = some b → (p.holds env ↔ b = true)
  | .tt, _, _, h | .ff, _, _, h => by
    simp only [Formula.truth?, Option.some.injEq] at h
    simp [Formula.holds, ← h]
  | .isTrue t, env, b, h => by
    simp only [Formula.truth?] at h
    split at h
    · rename_i x hx
      simp only [Option.some.injEq] at h
      simp [Formula.holds, Term.value?_sound slots span cs hinj hnested t env x hx, ← h]
    · cases h
  | .eq a c, env, b, h | .lt a c, env, b, h | .le a c, env, b, h => by
    simp only [Formula.truth?] at h
    split at h
    · rename_i x y hx hy
      simp only [Option.some.injEq] at h
      simp [Formula.holds, Term.value?_sound slots span cs hinj hnested a env x hx, Term.value?_sound slots span cs hinj hnested c env y hy, ← h]
    · cases h
  | .not p, env, b, h => by
    simp only [Formula.truth?] at h
    split at h
    · rename_i x hx
      simp only [Option.some.injEq] at h
      simp [Formula.holds, Formula.truth?_sound slots span cs hinj hnested p env x hx, ← h]
    · cases h
  | .and p q, env, b, h => by
    simp only [Formula.truth?] at h
    have ihp := Formula.truth?_sound slots span cs hinj hnested p env
    have ihq := Formula.truth?_sound slots span cs hinj hnested q env
    rcases and3_eq_some h with ⟨rfl, hp | hq⟩ | ⟨rfl, hp, hq⟩
    · simp [Formula.holds, ihp _ hp]
    · simp [Formula.holds, ihq _ hq]
    · simp [Formula.holds, ihp _ hp, ihq _ hq]
  | .or p q, env, b, h => by
    simp only [Formula.truth?] at h
    have ihp := Formula.truth?_sound slots span cs hinj hnested p env
    have ihq := Formula.truth?_sound slots span cs hinj hnested q env
    rcases or3_eq_some h with ⟨rfl, hp | hq⟩ | ⟨rfl, hp, hq⟩
    · simp [Formula.holds, ihp _ hp]
    · simp [Formula.holds, ihq _ hq]
    · simp [Formula.holds, ihp _ hp, ihq _ hq]
  | .imp p q, env, b, h => by
    simp only [Formula.truth?] at h
    have ihp := Formula.truth?_sound slots span cs hinj hnested p env
    have ihq := Formula.truth?_sound slots span cs hinj hnested q env
    rcases or3_eq_some h with ⟨rfl, hp | hq⟩ | ⟨rfl, hp, hq⟩
    · obtain ⟨x, hx, hx'⟩ := Option.map_eq_some_iff.1 hp
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hx'
      simp [Formula.holds, ihp _ hx, hx']
    · simp [Formula.holds, ihq _ hq]
    · obtain ⟨x, hx, hx'⟩ := Option.map_eq_some_iff.1 hp
      simp only [Bool.not_eq_eq_eq_not, Bool.not_false] at hx'
      simp [Formula.holds, ihp _ hx, ihq _ hq, hx']
  | .iff p q, env, b, h => by
    simp only [Formula.truth?] at h
    split at h
    · rename_i x y hx hy
      simp only [Option.some.injEq] at h
      rw [Formula.holds, Formula.truth?_sound slots span cs hinj hnested p env x hx, Formula.truth?_sound slots span cs hinj hnested q env y hy,
        ← h]
      cases x <;> cases y <;> simp
    · cases h
  | .all n body, env, b, h => by
    simp only [Formula.truth?] at h
    have ih := fun x => Formula.truth?_sound slots span cs hinj hnested body { env with bound := x :: env.bound }
    split at h
    · rename_i hf
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨r, hr, hr'⟩ := List.any_eq_true.1 hf
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      have hx' := beq_iff_eq.1 hr'
      simp only [Formula.holds, Bool.false_eq_true, iff_false, not_forall]
      exact ⟨x, lt_of_mem_tried hx, by simpa using ih x false hx'⟩
    · split at h
      · rename_i _ ht
        simp only [Option.some.injEq] at h
        subst h
        simp only [Formula.holds, iff_true]
        intro x hx
        have hmem : x ∈ tried cs n := by simp [tried, ht.1, List.mem_range, hx]
        have := List.all_eq_true.1 ht.2 _ (List.mem_map_of_mem hmem)
        exact (ih x true (beq_iff_eq.1 this)).2 rfl
      · cases h
  | .apart n p a b, env, r, h => by
    simp only [Formula.truth?] at h
    split at h
    · rename_i x y hx hy
      split at h
      · rename_i hc
        obtain ⟨rfl, hp, hxs, hys, hx', hy'⟩ := hc
        cases h
        simp only [Formula.holds, Term.value?_sound _ span cs hinj hnested a env x hx,
          Term.value?_sound _ span cs hinj hnested b env y hy, iff_true]
        exact hnested.nested p hp _ hxs _ hys hx' hy'
      · cases h
    · cases h
  | .distinct p a b q c d, env, r, h => by
    simp only [Formula.truth?] at h
    split at h
    · rename_i x y z w hx hy hz hw
      simp only [Option.some.injEq] at h
      rw [Formula.holds, Term.value?_sound slots span cs hinj hnested a env x hx,
        Term.value?_sound slots span cs hinj hnested b env y hy,
        Term.value?_sound slots span cs hinj hnested c env z hz,
        Term.value?_sound slots span cs hinj hnested d env w hw, ← h, decide_eq_true_eq]
      exact Iff.rfl
    · cases h
end

end Ratsol.Spec
