import RatsolTest.VC.Memory

/-!
# Several return values during symbolic execution

`vc_simp` reads the data of a return of two words or more as the words written there, and gives each
return value a statement asks for the equation with its own word.
-/

namespace RatsolTest.VC

open EvmYul Ratsol.Abi

/-- Memory after `mstore(128, x)`, `mstore(160, y)`, as `solc` writes two return values. -/
def twoValues (k x y : UInt256) : MachineState :=
  ((afterSlot k).mstore (.ofNat 128) x).mstore (.ofNat 160) y

example (k x y : UInt256) : ((twoValues k x y).evmReturn (.ofNat 128) (.ofNat 64)).H_return
    = x.toByteArray ++ y.toByteArray := by
  vc_simp [twoValues]

-- the values a statement asks for, each next to its bound and its word
example (k x y : UInt256) (P : Nat → Nat → Prop)
    (h : ∃ a, a < 2 ^ 256 ∧ x.toByteArray = (UInt256.ofNat a).toByteArray ∧
      ∃ b, b < 2 ∧ y.toByteArray = (UInt256.ofNat b).toByteArray ∧ P a b) :
    ∃ a, a < 2 ^ 256 ∧ ∃ b, b < 2 ∧
      ((twoValues k x y).evmReturn (.ofNat 128) (.ofNat 64)).H_return
        = (UInt256.ofNat a).toByteArray ++ (UInt256.ofNat b).toByteArray ∧ P a b := by
  vc_simp [twoValues]
  exact h

-- without `ensures`
example (k x y : UInt256)
    (h : ∃ a, a < 2 ^ 256 ∧ x.toByteArray = (UInt256.ofNat a).toByteArray ∧
      ∃ b, b < 2 ∧ y.toByteArray = (UInt256.ofNat b).toByteArray) :
    ∃ a, a < 2 ^ 256 ∧ ∃ b, b < 2 ∧
      ((twoValues k x y).evmReturn (.ofNat 128) (.ofNat 64)).H_return
        = (UInt256.ofNat a).toByteArray ++ (UInt256.ofNat b).toByteArray := by
  vc_simp [twoValues]
  exact h

-- a value that `ensures` equates with another one, whose place it takes
example (k x y : UInt256) (P : Nat → Prop)
    (h : ∃ a, a < 2 ^ 256 ∧ x.toByteArray = (UInt256.ofNat a).toByteArray ∧
      a < 2 ∧ y.toByteArray = (UInt256.ofNat a).toByteArray ∧ P a) :
    ∃ a, a < 2 ^ 256 ∧ ∃ b, b < 2 ∧
      ((twoValues k x y).evmReturn (.ofNat 128) (.ofNat 64)).H_return
        = (UInt256.ofNat a).toByteArray ++ (UInt256.ofNat b).toByteArray ∧ b = a ∧ P a := by
  vc_simp [twoValues]
  exact h

end RatsolTest.VC
