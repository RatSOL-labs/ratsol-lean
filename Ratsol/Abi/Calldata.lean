/-!
# Calldata encoding

Static ABI encoding of a call: a 4-byte function selector followed by one 32-byte big-endian word per
argument. Only static `uint256`/`address`-like arguments are covered so far.
-/

namespace Ratsol.Abi

/-- Big-endian bytes of `n`, `len` bytes long (`n` is taken modulo `256 ^ len`). -/
def beBytes (len n : Nat) : List UInt8 :=
  (List.range len).reverse.map (fun i => UInt8.ofNat (n / 256 ^ i % 256))

/-- Calldata for a call to the function with `selector`, with static arguments `args`. -/
def calldataOf (selector : Nat) (args : List Nat) : ByteArray :=
  ⟨⟨beBytes 4 selector ++ (args.map (beBytes 32)).flatten⟩⟩

end Ratsol.Abi
