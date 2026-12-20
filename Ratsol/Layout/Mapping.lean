import EvmYul.MachineStateOps

/-!
# Storage layout: mappings

Solidity stores the value of `m[k]`, for a mapping `m` declared at slot `p` and a value-type key `k`,
at the slot `keccak256(pad32(k) ‖ pad32(p))` (the Solidity documentation, "Layout of State Variables
in Storage"). `solc`'s Yul computes it as `mstore(0, k)`, `mstore(32, p)`, `keccak256(0, 64)`.

`mappingSlot` is that slot, built from the same pieces the Yul semantics uses for `keccak256`
(`MachineState.keccak256`): the 64 bytes are hashed with `ffi.KEC` and read back big-endian. `ffi.KEC`
calls a C implementation of keccak256 that is opaque to the Lean kernel, so proofs know nothing about
its values. Compiled code, such as the concrete scenarios,
computes the real hash.
-/

namespace Ratsol.Layout

open EvmYul

/-- The storage slot of `m[k]` for a mapping `m` at slot `p`. -/
def mappingSlot (p k : UInt256) : UInt256 :=
  .ofNat (fromByteArrayBigEndian (ffi.KEC (k.toByteArray ++ p.toByteArray)))

end Ratsol.Layout
