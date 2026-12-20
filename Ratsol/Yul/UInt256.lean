import EvmYul.UInt256

/-!
# `UInt256` lemmas for `simp`

EVMYulLean's `DecidableEq UInt256` instance does not reduce inside `simp`, so equalities between
literals such as `UInt256.ofNat 1 = UInt256.ofNat 2` would stay stuck. These lemmas turn them into
`Nat` arithmetic that `simp` evaluates.
-/

namespace Ratsol.UInt256

open EvmYul

theorem size_eq : EvmYul.UInt256.size = 2 ^ 256 := rfl

@[simp] theorem ofNat_eq_ofNat (a b : Nat) :
    UInt256.ofNat a = UInt256.ofNat b ↔ a % 2 ^ 256 = b % 2 ^ 256 := by
  constructor
  · intro h
    have := congrArg (fun x : UInt256 => x.val.val) h
    simpa [UInt256.ofNat, Id.run, Fin.ofNat, size_eq] using this
  · intro h
    simp only [UInt256.ofNat, Id.run, Fin.ofNat, UInt256.mk.injEq]
    apply Fin.ext
    simpa [size_eq] using h

end Ratsol.UInt256
