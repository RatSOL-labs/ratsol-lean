import Ratsol.VC.Step

/-!
# Calldata tests: three or more arguments

What a dispatcher reads from calldata with three or four static arguments, for any arguments, by
`simp` and by one step of symbolic execution, and what `msg.sig` reads.
-/

namespace RatsolTest.Abi.Calldata

open EvmYul Ratsol.Abi

variable (sel a b c d : Nat)

example : (calldataOf sel [a, b, c]).size = 100 := by simp
example : (calldataOf sel [a, b, c, d]).size = 132 := by simp

example : uInt256OfByteArray ((calldataOf sel [a, b, c]).readBytes 4 32) = .ofNat a := by simp
example : uInt256OfByteArray ((calldataOf sel [a, b, c]).readBytes 36 32) = .ofNat b := by simp
example : uInt256OfByteArray ((calldataOf sel [a, b, c]).readBytes 68 32) = .ofNat c := by simp
example : uInt256OfByteArray ((calldataOf sel [a, b, c, d]).readBytes 100 32) = .ofNat d := by simp

example : uInt256OfByteArray ((calldataOf sel [a, b, c]).readBytes 68 32) = .ofNat c := by
  vc_simp []

-- `msg.sig`, as `solc` reads it: the selector stays in the high 4 bytes
example : (uInt256OfByteArray ((calldataOf 0xc4e5557a [a]).readBytes 0 32)).land
    ((UInt256.ofNat 0xffffffff).shiftLeft (.ofNat 224)) = .ofNat (0xc4e5557a * 2 ^ 224) := by
  vc_simp []

-- an offset that is not the start of an argument is left as it is
example : uInt256OfByteArray ((calldataOf sel [a, b, c]).readBytes 5 32) = .ofNat a ∨ True := by
  fail_if_success (left; simp)
  right; trivial

end RatsolTest.Abi.Calldata
