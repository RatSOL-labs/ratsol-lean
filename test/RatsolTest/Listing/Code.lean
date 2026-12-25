import Ratsol.Yul.Elab
import Ratsol.Solc.Bytecode
import Ratsol.Tactic.KernelRfl
import Ratsol.Yul.Harness
import RatsolTest.Addresses
import RatsolTest.Listing.Interface

/-!
# Listing example: Yul code

Runtime Yul (`irOptimized`) of `src/Listing.sol` and its mutants in ratsol-examples, produced by `solc`
0.8.39 with the settings in that repository's `foundry.toml`, read from snapshots of that output by
the Yul parser.

Storage: slot 0 holds `seller` (`address`, bits 0 to 159) and `price` (`uint96`, bits 160 to 255);
slot 1 holds `expiry` (`uint64`, bits 0 to 63), `extensions` (`uint8`, bits 64 to 71) and `tag`
(`bytes4`, bits 72 to 103); slot 2 holds `terms` (`bytes32`).

A `bytes4` is in the high 32 bits of its word in calldata, in return data and on the stack, so `solc`
shifts it by 152 bits when it reads or writes `tag`. `extend` writes `expiry` and `extensions` with
one `sstore`.

Mutants: in `ListingTruncatedPrice`, `raise` adds without a check and truncates the sum to `uint96`;
in `ListingWrongTag`, `describe` takes the tag from the first four bytes of the terms.
-/

namespace RatsolTest.Listing

open EvmYul EvmYul.Yul EvmYul.Yul.Ast

/-- `solc`'s `irOptimized` output for `src/Listing.sol` in ratsol-examples. -/
def listingYul : String := include_str "Listing.yul"

/-- The runtime object of `Listing`. -/
def listingCode : YulContract := yul_runtime% listingYul

theorem listingCode_read : Ratsol.Yul.readRuntime listingYul = .ok listingCode := by kernel_rfl

/-- The creation code of `Listing`: the constructor, then the runtime object returned. -/
def listingCreation : YulContract := yul_creation% listingYul

theorem listingCreation_read : Ratsol.Yul.readCreation listingYul = .ok listingCreation := by
  kernel_rfl

/-- `solc`'s standard JSON output for the same compilation, with its creation and runtime bytecode. -/
def listingJson : String := include_str "Listing.json"

/-- The creation bytecode `solc` gave `Listing`. -/
def listingCreationBytes : ByteArray := solc_bytecode% listingJson "Listing" "bytecode"

/-- The runtime bytecode `solc` gave `Listing`. -/
def listingRuntimeBytes : ByteArray := solc_bytecode% listingJson "Listing" "deployedBytecode"

#guard (Ratsol.Solc.solcBytecode listingJson "Listing" "bytecode").toOption
  == some listingCreationBytes
#guard (Ratsol.Solc.solcBytecode listingJson "Listing" "deployedBytecode").toOption
  == some listingRuntimeBytes

/-- `solc`'s `irOptimized` output for `src/mutants/ListingTruncatedPrice.sol` in ratsol-examples. -/
def listingTruncatedPriceYul : String := include_str "ListingTruncatedPrice.yul"

/-- The runtime object of `ListingTruncatedPrice`. -/
def listingTruncatedPriceCode : YulContract := yul_runtime% listingTruncatedPriceYul

theorem listingTruncatedPriceCode_read :
    Ratsol.Yul.readRuntime listingTruncatedPriceYul = .ok listingTruncatedPriceCode := by kernel_rfl

/-- `solc`'s `irOptimized` output for `src/mutants/ListingWrongTag.sol` in ratsol-examples. -/
def listingWrongTagYul : String := include_str "ListingWrongTag.yul"

/-- The runtime object of `ListingWrongTag`. -/
def listingWrongTagCode : YulContract := yul_runtime% listingWrongTagYul

theorem listingWrongTagCode_read :
    Ratsol.Yul.readRuntime listingWrongTagYul = .ok listingWrongTagCode := by kernel_rfl

end RatsolTest.Listing
