import RatsolTest.Listing.Code
import Ratsol.Spec.Lemmas
import Ratsol.Tactic.KernelRfl
import Ratsol.Axioms

/-!
# Listing example: the specification

`Listing.spec` is a snapshot of `spec/Listing.spec` in ratsol-examples. The kernel checks that its
translation is exactly the statements written out below (`listingSpec_translate`). They show how each
type is read: a field of a packed slot is its bytes of the word (`Ratsol.Layout.Field.get`), and
`terms` is the whole word of slot 2. A `bytes4` is the number its four bytes write, which is what its
field holds, and its word in calldata and in return data is `2 ^ 224` times that number.

`listingCode` meets the specification by symbolic execution (`listing_meets`, in `VC.lean`).

The mutants do not meet it (`Mutants.lean`).
-/

namespace RatsolTest.Listing

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Yul Ratsol.Layout Ratsol.Spec

/-- The specification, from `spec/Listing.spec` in ratsol-examples. -/
def listingSpec : String := include_str "Listing.spec"

/-- What the specification is checked against: Listing's name, state variables and selectors, which
`lake exe crossCheck` compares with `solc`'s output. -/
def interface : Interface :=
  { contract := "Listing"
    vars := handWritten.vars
    selectors := handWritten.selectors
    unselected := [] }

abbrev sellerIn (σ : Storage) : Nat := (⟨0, 0, 20⟩ : Field).get (slotWord σ (.ofNat 0))
abbrev priceIn (σ : Storage) : Nat := (⟨0, 20, 12⟩ : Field).get (slotWord σ (.ofNat 0))
abbrev expiryIn (σ : Storage) : Nat := (⟨1, 0, 8⟩ : Field).get (slotWord σ (.ofNat 1))
abbrev extensionsIn (σ : Storage) : Nat := (⟨1, 8, 1⟩ : Field).get (slotWord σ (.ofNat 1))
abbrev tagIn (σ : Storage) : Nat := (⟨1, 9, 4⟩ : Field).get (slotWord σ (.ofNat 1))
abbrev termsIn (σ : Storage) : Nat := slotWord σ (.ofNat 2)

/-- `msg.value != 0 || msg.sender != seller`. -/
abbrev Refused (σ : Storage) (caller : AccountAddress) (value : UInt256) : Prop :=
  (value.toNat : Int) ≠ 0 ∨ (caller.val : Int) ≠ sellerIn σ

/-- What the specification asks of `raise(uint96)`. -/
def raiseStatement (code : YulContract) : Prop :=
  ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256) (x : Nat), x < 2 ^ 96 →
    let r := call code σ caller value selRaise [x]
    let reverts := Refused σ caller value ∨ ((2 ^ 96 - 1 : Nat) : Int) < priceIn σ + x
    (reverts → callReverted r = true) ∧
    (¬reverts → ∃ σ', storageAfter r = some σ' ∧
      ((priceIn σ' : Int) = priceIn σ + x ∧
        (((sellerIn σ' : Int) = sellerIn σ ∧ (expiryIn σ' : Int) = expiryIn σ) ∧
          (extensionsIn σ' : Int) = extensionsIn σ) ∧
        (tagIn σ' : Int) = tagIn σ ∧ (termsIn σ' : Int) = termsIn σ))

/-- What the specification asks of `extend(uint64)`. -/
def extendStatement (code : YulContract) : Prop :=
  ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256) (x : Nat), x < 2 ^ 64 →
    let r := call code σ caller value selExtend [x]
    let reverts := Refused σ caller value ∨
      (x : Int) ≤ expiryIn σ ∨ (extensionsIn σ : Int) = ((2 ^ 8 - 1 : Nat) : Int)
    (reverts → callReverted r = true) ∧
    (¬reverts → ∃ σ', storageAfter r = some σ' ∧
      (((expiryIn σ' : Int) = x ∧ (extensionsIn σ' : Int) = extensionsIn σ + 1) ∧
        (((sellerIn σ' : Int) = sellerIn σ ∧ (priceIn σ' : Int) = priceIn σ) ∧
          (tagIn σ' : Int) = tagIn σ) ∧ (termsIn σ' : Int) = termsIn σ))

/-- What the specification asks of `describe(bytes4,bytes32)`: the first argument's word is
`2 ^ 224 * t`, the second's is `x`, and `tag` must become `t`. -/
def describeStatement (code : YulContract) : Prop :=
  ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256) (t : Nat), t < 2 ^ 32 →
    ∀ x : Nat, x < 2 ^ 256 →
    let r := call code σ caller value selDescribe [2 ^ 224 * t, 2 ^ 0 * x]
    (Refused σ caller value → callReverted r = true) ∧
    (¬Refused σ caller value → ∃ σ', storageAfter r = some σ' ∧
      (((tagIn σ' : Int) = t ∧ (termsIn σ' : Int) = x) ∧
        ((sellerIn σ' : Int) = sellerIn σ ∧ (priceIn σ' : Int) = priceIn σ) ∧
        (expiryIn σ' : Int) = expiryIn σ ∧ (extensionsIn σ' : Int) = extensionsIn σ))

/-- Every field is as before. -/
abbrev Unchanged (σ σ' : Storage) : Prop :=
  (((sellerIn σ' : Int) = sellerIn σ ∧ (priceIn σ' : Int) = priceIn σ) ∧
    (expiryIn σ' : Int) = expiryIn σ) ∧
  (((extensionsIn σ' : Int) = extensionsIn σ ∧ (tagIn σ' : Int) = tagIn σ) ∧
    (termsIn σ' : Int) = termsIn σ)

/-- What the specification asks of a function that only reads, on the outcome `r` of a call: it
returns the word `word res` for some `res` below `bound` that `ok` relates to the storage. -/
def ReadsOnly (σ : Storage) (value : UInt256) (r : Outcome) (word : Nat → Nat)
    (bound : Nat) (ok : Nat → Storage → Prop) : Prop :=
  ((value.toNat : Int) ≠ 0 → callReverted r = true) ∧
  (¬(value.toNat : Int) ≠ 0 → ∃ σ', storageAfter r = some σ' ∧
    ∃ res, res < bound ∧ returnData r = some (UInt256.ofNat (word res)).toByteArray ∧
      (ok res σ' ∧ Unchanged σ σ'))

/-- What the specification asks of `isTagged(bytes4)`. -/
def isTaggedStatement (code : YulContract) : Prop :=
  ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256) (t : Nat), t < 2 ^ 32 →
    ReadsOnly σ value (call code σ caller value selIsTagged [2 ^ 224 * t]) id 2 fun res σ' =>
      ((res : Int) ≠ 0 ↔ (tagIn σ' : Int) = t)

/-- What the specification asks of a getter with selector `sel`, which returns `field`. -/
def getterStatement (code : YulContract) (sel : Nat) (word : Nat → Nat) (bound : Nat)
    (field : Storage → Nat) : Prop :=
  ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256),
    ReadsOnly σ value (call code σ caller value sel []) word bound fun res σ' =>
      (res : Int) = field σ'

/-- The translation of the specification is exactly the statements above, for any code. -/
theorem listingSpec_translate (code : YulContract) :
    translate interface code listingSpec
      = .ok [("raise(uint96)", raiseStatement code), ("extend(uint64)", extendStatement code),
          ("describe(bytes4,bytes32)", describeStatement code),
          ("isTagged(bytes4)", isTaggedStatement code),
          ("seller()", getterStatement code selSeller id (2 ^ 160) sellerIn),
          ("price()", getterStatement code selPrice id (2 ^ 96) priceIn),
          ("expiry()", getterStatement code selExpiry id (2 ^ 64) expiryIn),
          ("extensions()", getterStatement code selExtensions id (2 ^ 8) extensionsIn),
          ("tag()", getterStatement code selTag (2 ^ 224 * ·) (2 ^ 32) tagIn),
          ("terms()", getterStatement code selTerms (2 ^ 0 * ·) (2 ^ 256) termsIn)] := by
  kernel_rfl

#assert_proved listingSpec_translate

end RatsolTest.Listing
