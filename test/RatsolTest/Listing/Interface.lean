import Ratsol.Solc.CrossCheck
import Ratsol.VC.Unfold

/-!
# Listing example: state variables and selectors

What the proofs take as given about the interface of `src/Listing.sol` in ratsol-examples: its state
variables, in declaration order, and the selector of each function they call. `lake exe crossCheck`
compares both with `solc`'s output for the contract and its mutants.
-/

namespace RatsolTest.Listing

open Ratsol.Abi Ratsol.Layout Ratsol.Solc

@[vc_unfold] def selRaise : Nat := 0xf94630dc
@[vc_unfold] def selExtend : Nat := 0x6c7709c0
@[vc_unfold] def selDescribe : Nat := 0x9d1afd47
@[vc_unfold] def selIsTagged : Nat := 0xfd6200b6
@[vc_unfold] def selSeller : Nat := 0x08551a53
@[vc_unfold] def selPrice : Nat := 0xa035b1fe
@[vc_unfold] def selExpiry : Nat := 0xe184c9be
@[vc_unfold] def selExtensions : Nat := 0x24f159c2
@[vc_unfold] def selTag : Nat := 0x51f91066
@[vc_unfold] def selTerms : Nat := 0xd5025625

/-- Listing's state variables, in declaration order. -/
def stateVars : List Decl :=
  [⟨"seller", .address⟩, ⟨"price", .uint 96⟩, ⟨"expiry", .uint 64⟩, ⟨"extensions", .uint 8⟩,
    ⟨"tag", .fixedBytes 4⟩, ⟨"terms", .fixedBytes 32⟩]

/-- `seller` and `price` fill slot 0; `expiry`, `extensions` and `tag` share slot 1; `terms` takes
slot 2, because it does not fit after them. -/
theorem stateVars_layout :
    (layout stateVars).map (fun p => (p.name, p.slot, p.offset))
      = [("seller", 0, 0), ("price", 0, 20), ("expiry", 1, 0), ("extensions", 1, 8), ("tag", 1, 9),
          ("terms", 2, 0)] := by decide

/-- The facts above, for `lake exe crossCheck`: the state variables, and each selector constant with
the signature it stands for. -/
def handWritten : Expected where
  vars := stateVars
  selectors := [
    ("raise(uint96)", selRaise),
    ("extend(uint64)", selExtend),
    ("describe(bytes4,bytes32)", selDescribe),
    ("isTagged(bytes4)", selIsTagged),
    ("seller()", selSeller),
    ("price()", selPrice),
    ("expiry()", selExpiry),
    ("extensions()", selExtensions),
    ("tag()", selTag),
    ("terms()", selTerms)]

end RatsolTest.Listing
