import EvmYul.MachineStateOps
import Ratsol.Yul.UInt256

/-!
# Storage layout: mappings

Solidity stores the value of `m[k]`, for a mapping `m` declared at slot `p` and a value-type key `k`,
at the slot `keccak256(pad32(k) ‖ pad32(p))` (the Solidity documentation, "Layout of State Variables
in Storage"). `solc`'s Yul computes it as `mstore(0, k)`, `mstore(32, p)`, `keccak256(0, 64)`.

`mappingSlot` is that slot, built from the same pieces the Yul semantics uses for `keccak256`
(`MachineState.keccak256`): the 64 bytes are hashed with `ffi.KEC` and read back big-endian. `ffi.KEC`
calls a C implementation of keccak256 that is opaque to the Lean kernel, so proofs know nothing about
its values. Compiled code, such as the concrete scenarios, computes the real hash.

## Collision freedom is a hypothesis, not an axiom

Proofs about mappings need different keys to have different slots, and those slots to differ from
the slots of ordinary state variables. Nothing in Lean says so about `ffi.KEC`, and the usual
assumption, that nobody can find a keccak256 collision, is about feasibility, not a mathematical
fact. Ratsol states what it needs as `MappingSlotsInjective n` and takes it as an explicit hypothesis
of each theorem that uses it, instead of adding an axiom. The axiom policy is unchanged (a `PROVED`
theorem still depends on Lean's three standard axioms only), and every use of the assumption shows
in the theorem statement.

A false hypothesis would make such a theorem true for no reason, so its shape matters:

- It is stated for address keys (below `2^160`) and mappings at slots below `n`, not for all inputs.
  For all 64-byte inputs it is false for every function: there are more inputs than 256-bit slots.
  With 256-bit keys it is false as soon as `n ≥ 1`: an injective map from 256-bit keys to 256-bit
  slots hits every slot, slot 0 included. Mappings with `uint256` keys will need a weaker form, for
  example injectivity on the keys a proof actually touches.
- `slotsInjective_satisfiable` proves that some function has the property, for any `n ≤ 2^95`. That
  does not show `mappingSlot` has it (nothing can, inside Lean); it shows the hypothesis is not
  contradictory by its form.
-/

namespace Ratsol.Layout

open EvmYul

/-- The storage slot of `m[k]` for a mapping `m` at slot `p`. -/
def mappingSlot (p k : UInt256) : UInt256 :=
  .ofNat (fromByteArrayBigEndian (ffi.KEC (k.toByteArray ++ p.toByteArray)))

/-- `mappingSlot` as the Yul semantics computes it, for `simp` to fold. -/
theorem mappingSlot_fold (p k : UInt256) :
    UInt256.ofNat (fromByteArrayBigEndian (ffi.KEC (k.toByteArray ++ p.toByteArray)))
      = mappingSlot p k := rfl

/-- Collision freedom of a slot function `f` (`f p k` is the slot of `m[k]` for the mapping at slot
`p`), for a contract whose mappings and other state variables use slots below `n`:
1. different pairs of mapping slot and address key give different slots;
2. none of these slots is below `n`, so none is the slot of a state variable. -/
def SlotsInjective (f : UInt256 → UInt256 → UInt256) (n : Nat) : Prop :=
  (∀ p₁ p₂ k₁ k₂ : UInt256, p₁.toNat < n → p₂.toNat < n → k₁.toNat < 2 ^ 160 → k₂.toNat < 2 ^ 160 →
    f p₁ k₁ = f p₂ k₂ → p₁ = p₂ ∧ k₁ = k₂) ∧
  (∀ p k : UInt256, p.toNat < n → k.toNat < 2 ^ 160 → n ≤ (f p k).toNat)

/-- What Ratsol assumes about keccak256, for a contract with `n` static slots. -/
abbrev MappingSlotsInjective (n : Nat) : Prop := SlotsInjective mappingSlot n

/-- The hypothesis is not contradictory: some function is collision-free in this sense. -/
theorem slotsInjective_satisfiable (n : Nat) (hn : n ≤ 2 ^ 95) :
    ∃ f, SlotsInjective f n := by
  have hbound : ∀ p k : UInt256, p.toNat < n → k.toNat < 2 ^ 160 →
      n + k.toNat * n + p.toNat < 2 ^ 256 := by
    intro p k hp hk
    have : k.toNat * n ≤ (2 ^ 160 - 1) * n := Nat.mul_le_mul_right _ (by omega)
    have : (2 ^ 160 - 1) * n + 2 * n ≤ (2 ^ 160 + 1) * 2 ^ 95 := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul (by omega) hn
    have : (2 ^ 160 + 1) * 2 ^ 95 < 2 ^ 256 := by decide
    omega
  have toNat_eq : ∀ a b : UInt256, a.toNat = b.toNat → a = b := fun a b h => Ratsol.UInt256.ext' h
  refine ⟨fun p k => .ofNat (n + k.toNat * n + p.toNat), ?_, ?_⟩
  · intro p₁ p₂ k₁ k₂ hp₁ hp₂ hk₁ hk₂ h
    have h' := congrArg UInt256.toNat h
    simp only [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (hbound _ _ hp₁ hk₁),
      Nat.mod_eq_of_lt (hbound _ _ hp₂ hk₂)] at h'
    have hpos : 0 < n := by omega
    have e : k₁.toNat * n + p₁.toNat = k₂.toNat * n + p₂.toNat := by omega
    have hk : k₁.toNat = k₂.toNat := by
      have := congrArg (· / n) e
      simp only [Nat.add_comm (k₁.toNat * n), Nat.add_comm (k₂.toNat * n),
        Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hp₁, Nat.div_eq_of_lt hp₂] at this
      omega
    exact ⟨toNat_eq _ _ (by rw [hk] at e; omega), toNat_eq _ _ hk⟩
  · intro p k hp hk
    simp only [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (hbound _ _ hp hk)]
    omega

/-! ## Consequences for address keys -/

theorem addr_lt (a : AccountAddress) : a.val < 2 ^ 160 := by
  have hA : AccountAddress.size = 2 ^ 160 := by decide
  exact hA ▸ a.isLt

/-- An address, as a mapping key, fits in 160 bits. -/
theorem addrKey_lt (a : AccountAddress) : (UInt256.ofNat a.val).toNat < 2 ^ 160 := by
  have := addr_lt a
  rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact this

/-- Under collision freedom, different addresses have different slots in the same mapping. -/
theorem MappingSlotsInjective.addr_ne {n p : Nat} (hinj : MappingSlotsInjective n) (hp : p < n)
    {a b : AccountAddress} (h : a ≠ b) :
    mappingSlot (.ofNat p) (.ofNat a.val) ≠ mappingSlot (.ofNat p) (.ofNat b.val) := by
  intro he
  have hp' : (UInt256.ofNat p).toNat < n := by
    rw [Ratsol.UInt256.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hp
  have hk := (hinj.1 _ _ _ _ hp' hp' (addrKey_lt a) (addrKey_lt b) he).2
  have ha := addr_lt a; have hb := addr_lt b
  rw [Ratsol.UInt256.ofNat_eq_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hk
  exact h (Fin.ext (by omega))

/-- Under collision freedom, no address's slot in a mapping is one of the `n` static slots. -/
theorem MappingSlotsInjective.ne_static {n p j : Nat} (hinj : MappingSlotsInjective n) (hp : p < n)
    (hj : j < n) (a : AccountAddress) : mappingSlot (.ofNat p) (.ofNat a.val) ≠ .ofNat j := by
  intro he
  have hp' : (UInt256.ofNat p).toNat < n := by
    rw [Ratsol.UInt256.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hp
  have := hinj.2 _ _ hp' (addrKey_lt a)
  rw [he, Ratsol.UInt256.toNat_ofNat] at this
  have := Nat.mod_le j (2 ^ 256)
  omega

end Ratsol.Layout
