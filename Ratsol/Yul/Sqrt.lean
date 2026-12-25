import Ratsol.Math.Sqrt
import Ratsol.Yul.MulDiv

/-!
# OpenZeppelin's `Math.sqrt`, as `solc` compiles it

`fun_sqrt(a)` in `solc` 0.8.39's optimized Yul is `Math.sqrt(a)` of OpenZeppelin Contracts 5.7.
`call_sqrt` proves that a call of it, from any storage, memory and variables and with fuel at least
50, returns `⌊√a⌋` (`Nat.sqrt a`) and changes nothing. It never reverts.

As in `Ratsol.Yul.MulDiv`, the theorem is about a function definition, `sqrtDef`, not about a name:
it applies to a contract whose function table holds exactly this definition, which the kernel checks
for each compilation. The function divides by calls of `solc`'s helper, which must then be
`wrappingDivDef`.

The search for the first estimate is seven `if`s, so running the body on an unknown word would split
into `2 ^ 7` paths. Instead each statement of the search is run once (`exec_searchStep`), as a step
of `Ratsol.Math.seedStep` on the two variables it changes, and each division step once
(`exec_estimate`). The lemmas of `Ratsol.Math.Sqrt` give the value of the result.
-/

namespace Ratsol.Yul.Sqrt

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Math Ratsol
open Ratsol.Yul.MulDiv (wrappingDivDef)

/-! ## The code -/

/-- The start of the body: 0 and 1 are their own roots. -/
def smallCase : List Stmt := [
  <s var := 0>,
  <s if iszero(gt(var_a, 0x01)) {
       var := var_a
       leave
     }>,
  <s let var_aa := var_a>,
  <s let var_xn := 0x01>]

/-- The first comparison of the search, on the argument itself. -/
def searchFirst : Stmt :=
  <s if iszero(lt(var_a, shl(128, 1))) {
       var_aa := shr(0x80, var_a)
       var_xn := 0x010000000000000000
     }>

/-- `if iszero(lt(var_aa, 2 ^ (2 * m))) { var_aa := shr(2 * m, var_aa) var_xn := shl(m, var_xn) }`. -/
def searchStep (m : Nat) : Stmt :=
  .If (.Call (.inl .ISZERO) [.Call (.inl .LT) [.Var "var_aa", .Lit (.ofNat (2 ^ (2 * m)))]]) [
    .Let ["var_aa"] (some (.Call (.inl .SHR) [.Lit (.ofNat (2 * m)), .Var "var_aa"])),
    .Let ["var_xn"] (some (.Call (.inl .SHL) [.Lit (.ofNat m), .Var "var_xn"]))]

/-- The last comparison, after which the rest is not needed. -/
def searchLast : Stmt := <s if iszero(lt(var_aa, 0x04)) { var_xn := shl(0x01, var_xn) }>

/-- `helper(var_a, x)`. -/
def quotient (helper : YulFunctionName) (x : Identifier) : Expr :=
  .Call (.inr helper) [.Var "var_a", .Var x]

/-- `let y := shr(0x01, add(x, helper(var_a, x)))`. -/
def estimate (helper : YulFunctionName) (x y : Identifier) : Stmt :=
  .Let [y] (some (.Call (.inl .SHR) [.Lit (.ofNat 1),
    .Call (.inl .ADD) [.Var x, quotient helper x]]))

/-! ## Its statements -/

section Exec

variable {shared : SharedState .Yul} {store : VarStore} {co : Option YulContract}
  {acc : Account .Yul} {helper : YulFunctionName}

/-- A statement that ends normally, at the head of a block. -/
theorem exec_block_cons {n : Nat} {st : Stmt} {sts : List Stmt} {s : State}
    (h : exec n st co s = .ok (.Ok shared store)) :
    exec (n + 1) (.Block (st :: sts)) co s = exec n (.Block sts) co (.Ok shared store) := by
  rw [exec]
  simp only [h]

theorem exec_block_nil (n : Nat) (s : State) : exec (n + 1) (.Block []) co s = .ok s := by
  rw [exec]

/-- The variables during the search: the rest and the power of two found so far are `p`. -/
def searchStore (a : Nat) (p : Nat × Nat) : VarStore :=
  (((Finmap.insert "var_a" (.ofNat a) «default»).insert "var" (.ofNat 0)).insert "var_aa"
    (.ofNat p.1)).insert "var_xn" (.ofNat p.2)

theorem searchStore_insert (a : Nat) (p : Nat × Nat) (u v : UInt256) :
    ((searchStore a p).insert "var_aa" u).insert "var_xn" v
      = (((Finmap.insert "var_a" (.ofNat a) «default»).insert "var" (.ofNat 0)).insert "var_aa"
          u).insert "var_xn" v := by
  apply Finmap.ext_lookup
  intro k
  by_cases h1 : k = "var_xn"
  · subst h1; simp
  by_cases h2 : k = "var_aa"
  · subst h2; simp [Finmap.lookup_insert_of_ne]
  simp [searchStore, Finmap.lookup_insert_of_ne, h1, h2]

/-- The first comparison. -/
theorem exec_searchFirst (n : Nat) {a : Nat} (ha : a < 2 ^ 256) :
    exec (n + 12) searchFirst co (.Ok shared (searchStore a (a, 1)))
      = .ok (.Ok shared (searchStore a (seedStep 64 (a, 1)))) := by
  have hlt := UInt256.lt_ofNat a (2 ^ 128)
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by decide)] at hlt
  unfold seedStep searchFirst
  split
  · rename_i h
    rw [ite_eq_left h] at hlt
    simp only [Nat.reducePow] at hlt
    simp only [searchStore]
    yul_exec [hlt]
  · rename_i h
    rw [ite_eq_right h] at hlt
    simp only [Nat.reducePow] at hlt
    simp only [searchStore]
    yul_exec [hlt]
    refine Eq.trans (searchStore_insert a (a, 1) _ _) ?_
    simp only [Nat.reducePow] at ha ⊢
    rw [Nat.mod_eq_of_lt ha, Nat.shiftRight_eq_div_pow]

/-- A later comparison. -/
theorem exec_searchStep (n : Nat) {a m : Nat} {p : Nat × Nat} (hm : 2 * m < 256)
    (h1 : p.1 < 2 ^ 256) (h2 : p.2 * 2 ^ m < 2 ^ 256) :
    exec (n + 12) (searchStep m) co (.Ok shared (searchStore a p))
      = .ok (.Ok shared (searchStore a (seedStep m p))) := by
  have hc : 2 ^ (2 * m) < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) hm
  unfold seedStep searchStep
  split
  · rename_i h
    have hlt : (UInt256.ofNat p.1).lt (.ofNat (2 ^ (2 * m))) = .ofNat 1 := by
      rw [UInt256.lt_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hc, ite_eq_left h]
    simp only [searchStore]
    yul_exec [hlt]
  · rename_i h
    have hlt : (UInt256.ofNat p.1).lt (.ofNat (2 ^ (2 * m))) = .ofNat 0 := by
      rw [UInt256.lt_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hc, ite_eq_right h]
    rw [searchStore]
    yul_exec [hlt]
    rw [← searchStore, searchStore_insert, searchStore]
    simp only [Nat.reducePow] at h1 h2 ⊢
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega : 2 * m < _),
      Nat.mod_eq_of_lt (by omega : m < _), ite_eq_right (by omega), ite_eq_right (by omega),
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m)) h2),
      Nat.mod_eq_of_lt h2]

/-- The last comparison: only the power of two changes. -/
theorem exec_searchLast (n : Nat) {a : Nat} {p : Nat × Nat} (h1 : p.1 < 2 ^ 256)
    (h2 : p.2 * 2 < 2 ^ 256) :
    exec (n + 12) searchLast co (.Ok shared (searchStore a p))
      = .ok (.Ok shared (searchStore a (p.1, (seedStep 1 p).2))) := by
  have hlt := UInt256.lt_ofNat p.1 4
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by decide)] at hlt
  unfold seedStep searchLast
  split
  · rename_i h
    rw [ite_eq_left (show p.1 < 4 from h)] at hlt
    simp only [searchStore]
    yul_exec [hlt]
  · rename_i h
    rw [ite_eq_right (show ¬p.1 < 4 from h)] at hlt
    rw [searchStore]
    yul_exec [hlt]
    simp only [Nat.reducePow] at h2 ⊢
    rw [searchStore, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : p.2 < _), Nat.pow_one,
      Nat.mod_eq_of_lt h2]

/-- A step of Newton's method. `x` holds the estimate `v`. -/
theorem exec_estimate (n : Nat) {a v : Nat} {x y : Identifier}
    (hacc : shared.accountMap.find? shared.executionEnv.codeOwner = some acc)
    (hw : (co.getD acc.code).functions.lookup helper = some wrappingDivDef)
    (ha : a < 2 ^ 256) (h0 : 0 < v) (hsum : v + a / v < 2 ^ 256)
    (hla : store.lookup "var_a" = some (.ofNat a)) (hlx : store.lookup x = some (.ofNat v)) :
    exec (n + 25) (estimate helper x y) co (.Ok shared store)
      = .ok (.Ok shared (store.insert y (.ofNat (sqrtStep a v)))) := by
  have hv : v < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsum
  have hz : (UInt256.ofNat v).isZero = .ofNat 0 := by
    rw [UInt256.isZero_ofNat, Nat.mod_eq_of_lt hv, ite_eq_right (by omega)]
  have hma : "var_a" ∈ store := Finmap.mem_of_lookup_eq_some hla
  have hmx : x ∈ store := Finmap.mem_of_lookup_eq_some hlx
  unfold estimate quotient
  yul_exec [hacc, hw, wrappingDivDef, hla, hlx, hma, hmx, hz]
  simp only [Nat.reducePow] at ha hv hsum
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hsum, Nat.shiftRight_eq_div_pow]
  rfl

/-- The last statement: the estimate `v`, less one if it is too large. -/
theorem exec_result (n : Nat) {a v : Nat} {x : Identifier}
    (hacc : shared.accountMap.find? shared.executionEnv.codeOwner = some acc)
    (hw : (co.getD acc.code).functions.lookup helper = some wrappingDivDef)
    (ha : a < 2 ^ 256) (hv : v < 2 ^ 256) (h0 : 0 < v)
    (hla : store.lookup "var_a" = some (.ofNat a)) (hlx : store.lookup x = some (.ofNat v)) :
    exec (n + 25) (.Let ["var"] (some (.Call (.inl .SUB) [.Var x,
        .Call (.inl .GT) [.Var x, quotient helper x]]))) co (.Ok shared store)
      = .ok (.Ok shared (store.insert "var" (.ofNat (v - if a / v < v then 1 else 0)))) := by
  have hz : (UInt256.ofNat v).isZero = .ofNat 0 := by
    rw [UInt256.isZero_ofNat, Nat.mod_eq_of_lt hv, ite_eq_right (by omega)]
  have hgt : (UInt256.ofNat v).gt ((UInt256.ofNat a).div (.ofNat v))
      = .ofNat (if a / v < v then 1 else 0) := by
    rw [UInt256.div_ofNat, UInt256.gt_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hv,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self a v) ha)]
    split <;> rfl
  have hsub : (UInt256.ofNat v).sub (.ofNat (if a / v < v then 1 else 0))
      = .ofNat (v - if a / v < v then 1 else 0) := by
    rw [UInt256.sub_ofNat, UInt256.ofNat_eq_ofNat]
    split <;> omega
  have hma : "var_a" ∈ store := Finmap.mem_of_lookup_eq_some hla
  have hmx : x ∈ store := Finmap.mem_of_lookup_eq_some hlx
  unfold quotient
  yul_exec [hacc, hw, wrappingDivDef, hla, hlx, hma, hmx, hz, hgt, hsub, -UInt256.div_ofNat,
    -UInt256.gt_ofNat, -UInt256.sub_ofNat]

theorem seedStep_le {m b c : Nat} {p : Nat × Nat} (h1 : p.1 < b) (h2 : p.2 ≤ c) :
    (seedStep m p).1 < b ∧ (seedStep m p).2 ≤ c * 2 ^ m := by
  unfold seedStep
  split
  · exact ⟨h1, Nat.le_trans h2 (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m))⟩
  · exact ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h1, Nat.mul_le_mul_right _ h2⟩

/-- The search leaves the seed in `var_xn`. -/
theorem exec_search (n : Nat) {a : Nat} (ha : a < 2 ^ 256) (sts : List Stmt) :
    ∃ rest, exec (n + 20) (.Block (searchFirst :: searchStep 32 :: searchStep 16 :: searchStep 8 ::
        searchStep 4 :: searchStep 2 :: searchLast :: sts)) co (.Ok shared (searchStore a (a, 1)))
      = exec (n + 13) (.Block sts) co (.Ok shared (searchStore a (rest, seed a))) := by
  have b1 := seedStep_le (m := 64) (p := (a, 1)) ha (Nat.le_refl 1)
  have b2 := seedStep_le (m := 32) b1.1 b1.2
  have b3 := seedStep_le (m := 16) b2.1 b2.2
  have b4 := seedStep_le (m := 8) b3.1 b3.2
  have b5 := seedStep_le (m := 4) b4.1 b4.2
  have b6 := seedStep_le (m := 2) b5.1 b5.2
  refine ⟨(seedStep 2 (seedStep 4 (seedStep 8 (seedStep 16 (seedStep 32
    (seedStep 64 (a, 1))))))).1, ?_⟩
  rw [exec_block_cons (exec_searchFirst (n + 7) ha),
    exec_block_cons (exec_searchStep (n + 6) (by decide) b1.1 (by omega)),
    exec_block_cons (exec_searchStep (n + 5) (by decide) b2.1 (by omega)),
    exec_block_cons (exec_searchStep (n + 4) (by decide) b3.1 (by omega)),
    exec_block_cons (exec_searchStep (n + 3) (by decide) b4.1 (by omega)),
    exec_block_cons (exec_searchStep (n + 2) (by decide) b5.1 (by omega)),
    exec_block_cons (exec_searchLast (n + 1) b6.1 (by omega))]
  rfl

/-- The start of the body, for an argument above 1. -/
theorem exec_smallCase (n : Nat) {a : Nat} (h1 : 1 < a) (ha : a < 2 ^ 256) (sts : List Stmt) :
    exec (n + 24) (.Block (smallCase ++ sts)) co
        (.Ok shared (Finmap.insert "var_a" (.ofNat a) «default»))
      = exec (n + 20) (.Block sts) co (.Ok shared (searchStore a (a, 1))) := by
  have hgt : (UInt256.ofNat a).gt (.ofNat 1) = .ofNat 1 := by
    rw [UInt256.gt_ofNat, Nat.mod_eq_of_lt ha, ite_eq_left (by omega)]
  simp only [smallCase, searchStore, List.cons_append, List.nil_append]
  yul_exec [hgt]

/-- The first estimate, from the seed `s`. -/
theorem exec_first (n : Nat) {s : Nat} (hs : s < 2 ^ 128)
    (hl : store.lookup "var_xn" = some (.ofNat s)) :
    exec (n + 12) <s let result := shr(0x01, mul(0x03, var_xn))> co (.Ok shared store)
      = .ok (.Ok shared (store.insert "result" (.ofNat (3 * s / 2)))) := by
  have hm : "var_xn" ∈ store := Finmap.mem_of_lookup_eq_some hl
  yul_exec [hl, hm]
  simp only [Nat.reducePow] at hs ⊢
  rw [Nat.mod_eq_of_lt (by omega : 3 * s < _), Nat.shiftRight_eq_div_pow]

/-- An estimate `v` for the root of `a`, from the seed `s`: large enough to divide by, and far below
`2 ^ 256`. -/
def Estimate (a s v : Nat) : Prop :=
  0 < s ∧ s * s ≤ a ∧ a < 4 * (s * s) ∧ s < 2 ^ 128 ∧ s ≤ v ∧ v ≤ 2 ^ 130

theorem Estimate.div_lt {a s v : Nat} (h : Estimate a s v) : a / v < 4 * s := by
  obtain ⟨_, _, ha, _, h1, _⟩ := h
  refine Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le ha ?_)
  rw [Nat.mul_left_comm v]
  exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right s h1)

theorem Estimate.step {a s v : Nat} (h : Estimate a s v) : Estimate a s (sqrtStep a v) := by
  have hd := h.div_lt
  obtain ⟨h0, hs, ha, hs', h1, h2⟩ := h
  refine ⟨h0, hs, ha, hs', le_newton hs (by omega), ?_⟩
  unfold sqrtStep
  generalize a / v = q at *
  omega

/-- `exec_estimate` at the head of a block, from an estimate. -/
theorem exec_block_estimate (n : Nat) {a s v : Nat} {x y : Identifier} {sts : List Stmt}
    (hacc : shared.accountMap.find? shared.executionEnv.codeOwner = some acc)
    (hw : (co.getD acc.code).functions.lookup helper = some wrappingDivDef)
    (ha : a < 2 ^ 256) (h : Estimate a s v)
    (hla : store.lookup "var_a" = some (.ofNat a)) (hlx : store.lookup x = some (.ofNat v)) :
    exec (n + 26) (.Block (estimate helper x y :: sts)) co (.Ok shared store)
      = exec (n + 25) (.Block sts) co (.Ok shared (store.insert y (.ofNat (sqrtStep a v)))) := by
  have hd := h.div_lt
  obtain ⟨h0, _, _, hs', h1, h2⟩ := h
  refine exec_block_cons (exec_estimate n hacc hw ha (by omega) ?_ hla hlx)
  generalize a / v = q at *
  omega

/-! ## Calls -/

variable {f : String}

/-- The steps after the search, with the seed `s` in `var_xn`. -/
def refinement (helper : YulFunctionName) : List Stmt := [
  <s let result := shr(0x01, mul(0x03, var_xn))>,
  estimate helper "result" "result_1",
  estimate helper "result_1" "result_2",
  estimate helper "result_2" "result_3",
  estimate helper "result_3" "result_4",
  estimate helper "result_4" "result_5",
  estimate helper "result_5" "result_6",
  .Let ["var"] (some (.Call (.inl .SUB) [.Var "result_6",
    .Call (.inl .GT) [.Var "result_6", quotient helper "result_6"]]))]

theorem exec_refinement (n : Nat) {a s : Nat} (ha : a < 2 ^ 256)
    (hacc : shared.accountMap.find? shared.executionEnv.codeOwner = some acc)
    (hw : (co.getD acc.code).functions.lookup helper = some wrappingDivDef)
    (h : Estimate a s (3 * s / 2))
    (hla : store.lookup "var_a" = some (.ofNat a))
    (hlx : store.lookup "var_xn" = some (.ofNat s)) :
    ∃ store' : VarStore, exec (n + 38) (.Block (refinement helper)) co (.Ok shared store)
      = .ok (.Ok shared (store'.insert "var" (.ofNat (sqrtSteps a (3 * s / 2)
          - if a / sqrtSteps a (3 * s / 2) < sqrtSteps a (3 * s / 2) then 1 else 0)))) := by
  have h6 := h.step.step.step.step.step.step
  have hs : s < 2 ^ 128 := h.2.2.2.1
  refine ⟨_, (exec_block_cons (exec_first (n + 25) hs hlx)).trans <|
    (exec_block_estimate (n + 11) hacc hw ha h ?_ (Finmap.lookup_insert _)).trans <|
    (exec_block_estimate (n + 10) hacc hw ha h.step ?_ (Finmap.lookup_insert _)).trans <|
    (exec_block_estimate (n + 9) hacc hw ha h.step.step ?_ (Finmap.lookup_insert _)).trans <|
    (exec_block_estimate (n + 8) hacc hw ha h.step.step.step ?_ (Finmap.lookup_insert _)).trans <|
    (exec_block_estimate (n + 7) hacc hw ha h.step.step.step.step ?_
      (Finmap.lookup_insert _)).trans <|
    (exec_block_estimate (n + 6) hacc hw ha h.step.step.step.step.step ?_
      (Finmap.lookup_insert _)).trans <|
    (exec_block_cons (exec_result (n + 5) hacc hw ha
      (Nat.lt_of_le_of_lt h6.2.2.2.2.2 (by decide)) (Nat.lt_of_lt_of_le h.1 h6.2.2.2.2.1) ?_
      (Finmap.lookup_insert _))).trans (exec_block_nil (n + 29) _)⟩
  all_goals simp [Finmap.lookup_insert_of_ne, hla]

/-- `fun_sqrt`, with the name of the division helper: `wrapping_div_uint256`, or
`checked_div_uint256` when the contract also divides outside an `unchecked` block. -/
def sqrtDef (helper : YulFunctionName) : FunctionDefinition :=
  .Def ["var_a"] ["var"] (smallCase ++ searchFirst :: searchStep 32 :: searchStep 16 ::
    searchStep 8 :: searchStep 4 :: searchStep 2 :: searchLast :: refinement helper)

/-- The body for `a` above 1, from the variables a call starts with. -/
theorem exec_body (n : Nat) {a : Nat} (h1 : 1 < a) (ha : a < 2 ^ 256)
    (hacc : shared.accountMap.find? shared.executionEnv.codeOwner = some acc)
    (hw : (co.getD acc.code).functions.lookup helper = some wrappingDivDef) :
    ∃ store' : VarStore, exec (n + 49) (.Block (sqrtDef helper).body) co
        (.Ok shared (Finmap.insert "var_a" (.ofNat a) «default»))
      = .ok (.Ok shared (store'.insert "var" (.ofNat a.sqrt))) := by
  obtain ⟨k, hk, hseed, hle, hlt⟩ := seed_spec (by omega) ha
  have h0 : 0 < seed a := hseed ▸ Nat.two_pow_pos k
  have hs : seed a < 2 ^ 128 := hseed ▸ Nat.pow_lt_pow_right (by decide) hk
  obtain ⟨rest, hsearch⟩ := exec_search (co := co) (shared := shared) (n + 25) ha
    (refinement helper)
  obtain ⟨store', hrefine⟩ := exec_refinement (co := co) (store := searchStore a (rest, seed a)) n ha
    hacc hw ⟨h0, hle, hlt, hs, by omega, by omega⟩ (by simp [searchStore, Finmap.lookup_insert_of_ne])
    (Finmap.lookup_insert _)
  rw [← sqrtNewton_eq (by omega : 0 < a) ha]
  exact ⟨store', (exec_smallCase (n + 25) h1 ha _).trans (hsearch.trans hrefine)⟩

/-! ## Calls -/

variable {f : YulFunctionName}

/-- What a call of `fun_sqrt(a)` does, with fuel at least 50: it returns `⌊√a⌋` and leaves the state as
it was. `code` is the code the call runs in. -/
theorem call_sqrt (fuel : Nat) {a : Nat} (ha : a < 2 ^ 256)
    (hacc : shared.accountMap.find? shared.executionEnv.codeOwner = some acc)
    (hf : (co.getD acc.code).functions.lookup f = some (sqrtDef helper))
    (hw : (co.getD acc.code).functions.lookup helper = some wrappingDivDef) :
    call (fuel + 50) [.ofNat a] (some f) co (.Ok shared store)
      = .ok (.Ok shared store, [.ofNat a.sqrt]) := by
  rw [call]
  simp only [Yul.State.sharedState, Yul.State.executionEnv, hacc, hf]
  rcases Nat.lt_or_ge 1 a with h1 | h1
  · obtain ⟨store', hbody⟩ := exec_body (co := co) fuel h1 ha hacc hw
    have hinit : (Yul.State.Ok shared store).initcall (sqrtDef helper).params [.ofNat a]
        = .Ok shared (Finmap.insert "var_a" (.ofNat a) «default») := rfl
    simp only [hinit, Yul.State.mkOk]
    rw [hbody]
    simp [sqrtDef, FunctionDefinition.rets, Yul.State.lookup!, Yul.State.reviveJump,
      Yul.State.overwrite?, Yul.State.setStore]
  · have hgt : (UInt256.ofNat a).gt (.ofNat 1) = .ofNat 0 := by
      rw [UInt256.gt_ofNat, Nat.mod_eq_of_lt ha, ite_eq_right (by omega)]
    have hsq : a.sqrt = a := by
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> rfl
    simp only [sqrtDef, smallCase, List.cons_append, List.nil_append]
    yul_exec [hgt, hsq]

/-- The contract `c` has OpenZeppelin's `sqrt` as its function `f`. -/
def HasSqrt (c : YulContract) (f : YulFunctionName) : Prop :=
  ∃ helper, c.functions.lookup f = some (sqrtDef helper) ∧
    c.functions.lookup helper = some wrappingDivDef

theorem HasSqrt.byCall {c : YulContract} {f helper : YulFunctionName}
    (h : c.functions.lookup f = some (sqrtDef helper))
    (hw : c.functions.lookup helper = some wrappingDivDef) : HasSqrt c f :=
  ⟨_, h, hw⟩

/-- `call_sqrt` for a word with the value `a`, in the contract `c` that `hcode` says the call runs in:
the form in which symbolic execution rewrites a call. -/
theorem HasSqrt.call_eq {c : YulContract} {f : YulFunctionName} (h : HasSqrt c f) {n : Nat}
    (hn : 50 ≤ n) {x : UInt256} {a : Nat} (ha : x.toNat = a)
    (hcode : (shared.accountMap.find? shared.executionEnv.codeOwner).map (fun a => co.getD a.code)
      = some c) :
    call n [x] (some f) co (.Ok shared store) = .ok (.Ok shared store, [.ofNat a.sqrt]) := by
  obtain ⟨acc, hacc, hc⟩ := Option.map_eq_some_iff.1 hcode
  obtain ⟨helper, hf, hw⟩ := h
  obtain ⟨x, hx, rfl⟩ := UInt256.exists_ofNat x
  subst hc ha
  simp only [UInt256.toNat_ofNat, Nat.mod_eq_of_lt hx]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact call_sqrt k hx hacc hf hw

end Exec

end Ratsol.Yul.Sqrt
