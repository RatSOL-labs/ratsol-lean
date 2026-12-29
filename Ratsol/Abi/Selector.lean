import EvmYul.FFI.ffi
import Ratsol.Abi.Types

/-!
# Function signatures and selectors

A function is called by its selector: the first 4 bytes of the keccak256 hash of its canonical
signature, the function's name followed by its parameters' ABI type names in parentheses, separated
by commas, without spaces (`include(uint128)`, `transfer(address,uint256)`). The ABI name of a struct is
the tuple of its members' types: `setLimits((uint128,bool,address))`.

For a `public` state variable, `solc` generates a getter function with the variable's name. A
variable of a value type has a getter without parameters; for a mapping, the getter takes the key,
and for a mapping of mappings, each key in turn (`getterParams`).

`selector` calls the C implementation of keccak256 that the Yul semantics uses. The Lean kernel
cannot evaluate it, so selectors are computed by compiled code and compared with `solc`'s
`methodIdentifiers` (`Ratsol.Solc.CrossCheck`): agreement is a check, not a proof. Proofs take a
selector as a number, so a wrong selector would make a theorem talk about calldata that calls
another function, or none, and this check is what rules that out.
-/

namespace Ratsol.Abi

/-- The ABI name of a type, where `tuples` has those of the structs, by name. -/
def SolType.abiName (tuples : List (String × String)) (t : SolType) : String :=
  match t with
  | .struct s => (tuples.lookup s).getD t.name
  | t => t.name

/-- `(T1,T2)`: the ABI names of `types` as a tuple. -/
def tupleName (tuples : List (String × String)) (types : List SolType) : String :=
  "(" ++ ",".intercalate (types.map (SolType.abiName tuples)) ++ ")"

/-- The canonical signature of the function `name` with parameters `params`, where `tuples` has the ABI
names of the structs. -/
def signature (name : String) (params : List SolType) (tuples : List (String × String) := []) : String :=
  name ++ tupleName tuples params

/-- The parameters of the getter of a public state variable of type `t`: one per mapping key. -/
def getterParams : SolType → List SolType
  | .mapping key value => key :: getterParams value
  | _ => []

/-- The selector of the function with signature `sig`: the first 4 bytes of `keccak256(sig)`,
big-endian. Computed by native code only. -/
def selector (sig : String) : Nat :=
  ((ffi.KEC sig.toUTF8).data.toList.take 4).foldl (fun n b => 256 * n + b.toNat) 0

end Ratsol.Abi
