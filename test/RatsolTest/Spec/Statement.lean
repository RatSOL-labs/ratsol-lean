import Ratsol.Spec.Statement
import Ratsol.Tactic.KernelRfl

/-!
# Translating a specification: the statements

For a contract with one `address` in slot 0, `translate` gives, for any code, exactly the two
statements written out below (checked by the kernel, `kernel_rfl`). A wrong statement is rejected:
`(kernel) declaration type mismatch`.

The statements show the shape of every translation: the arguments range over their types, the call
reverts exactly when `reverts_if` holds, and otherwise it ends normally and `ensures` holds, with
`result` the value it returns.

With an invariant and a ghost variable (`ledger`), a function's statement quantifies the ghost's
value before the call, assumes the invariant before the call and asks for it after, with the ghost
updated; the deployment's statement asks for the invariant with the ghost at its initial value.
-/

namespace RatsolTest.Spec.Statement

open EvmYul EvmYul.Yul Ratsol.Spec Ratsol.Layout Ratsol.Yul

def iface : Interface :=
  { contract := "Owner"
    vars := [⟨"owner", .address⟩]
    selectors := [("setOwner(address)", 0x13af4035), ("owner()", 0x8da5cb5b)]
    unselected := [] }

def text : String := "spec Owner {
  function setOwner(address newOwner) {
    reverts_if msg.value != 0 || msg.sender != owner;
    ensures owner == newOwner;
  }
  function owner() returns (address) {
    reverts_if msg.value != 0;
    ensures result == owner;
  }
}"

def ownerField : Field := ⟨0, 0, 20⟩

def setOwnerStatement (code : Ast.YulContract) : Prop :=
  ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256) (newOwner : Nat), newOwner < 2 ^ 160 →
    let r := call code σ caller value 0x13af4035 [newOwner]
    ((value.toNat : Int) ≠ 0 ∨ (caller.val : Int) ≠ (ownerField.get (slotWord σ (.ofNat 0)) : Int) →
      callReverted r = true) ∧
    (¬((value.toNat : Int) ≠ 0 ∨ (caller.val : Int) ≠ (ownerField.get (slotWord σ (.ofNat 0)) : Int)) →
      ∃ σ', storageAfter r = some σ' ∧ (ownerField.get (slotWord σ' (.ofNat 0)) : Int) = newOwner)

def ownerStatement (code : Ast.YulContract) : Prop :=
  ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256),
    let r := call code σ caller value 0x8da5cb5b []
    ((value.toNat : Int) ≠ 0 → callReverted r = true) ∧
    (¬(value.toNat : Int) ≠ 0 →
      ∃ σ', storageAfter r = some σ' ∧
        ∃ res, res < 2 ^ 160 ∧ returnData r = some (UInt256.ofNat res).toByteArray ∧
          (res : Int) = (ownerField.get (slotWord σ' (.ofNat 0)) : Int))

theorem translate_text (code : Ast.YulContract) :
    translate iface code text = .ok [("setOwner(address)", setOwnerStatement code),
      ("owner()", ownerStatement code)] := by kernel_rfl

-- `Meets` is the conjunction of the statements.
theorem meets_iff (code : Ast.YulContract) :
    Meets iface code text ↔ setOwnerStatement code ∧ ownerStatement code := by
  simp [Meets, translate_text]

-- With a mapping, every statement assumes collision freedom for the contract's slots.
theorem translate_mapping (code : Ast.YulContract) :
    translate { contract := "C", vars := [⟨"m", .mapping .address (.uint 256)⟩, ⟨"n", .uint 8⟩], selectors := [("f()", 7)], unselected := [] } code
      "spec C { function f() { } }"
      = .ok [("f()", MappingSlotsInjective 2 → ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256),
          let r := call code σ caller value 7 []
          (False → callReverted r = true) ∧ (¬False → ∃ σ', storageAfter r = some σ' ∧ True))] := by
  kernel_rfl

-- An entry of a mapping inside a mapping: before what the call does, the statement assumes of keccak256
-- what `slots` says about that entry.
theorem translate_nested (code : Ast.YulContract) :
    translate { contract := "C", vars := [⟨"m", .mapping .address (.mapping .address (.uint 256))⟩], selectors := [("f(address)", 7)], unselected := [] } code
      "spec C { function f(address a) { ensures m[msg.sender][a] == 1; } }"
      = .ok [("f(address)", MappingSlotsInjective 1 →
          ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256), ∀ a : Nat, a < 2 ^ 160 →
          NestedSlotApart 1 0 (caller.val : Int).toNat (a : Int).toNat →
          let r := call code σ caller value 7 [a]
          (False → callReverted r = true) ∧ (¬False → ∃ σ', storageAfter r = some σ' ∧
            (slotWord σ' (mappingSlot (mappingSlot (.ofNat 0) (.ofNat (caller.val : Int).toNat))
              (.ofNat (a : Int).toNat)) : Int) = (1 : Nat)))] := by
  kernel_rfl

-- A `bytesN` is at the high end of its word, as an argument and as a return value, and is the number
-- its field holds in storage.
theorem translate_bytes (code : Ast.YulContract) :
    translate { contract := "C", vars := [⟨"tag", .fixedBytes 4⟩], selectors := [("f(bytes4,bool)", 7)], unselected := [] } code
      "spec C { function f(bytes4 t, bool b) returns (bytes32) { ensures tag == t; } }"
      = .ok [("f(bytes4,bool)", ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256),
          ∀ t < 2 ^ 32, ∀ b < 2,
          let r := call code σ caller value 7 [2 ^ 224 * t, b]
          (False → callReverted r = true) ∧ (¬False → ∃ σ', storageAfter r = some σ' ∧
            ∃ res, res < 2 ^ 256 ∧ returnData r = some (UInt256.ofNat (2 ^ 0 * res)).toByteArray ∧
              (((⟨0, 0, 4⟩ : Ratsol.Layout.Field).get (slotWord σ' (.ofNat 0)) : Int) = t)))] := by
  kernel_rfl

-- An `int24` has its sign in every bit above the 24, as an argument and as a return value, and a
-- specification reads the integer it stands for.
theorem translate_signed (code : Ast.YulContract) :
    translate { contract := "C", vars := [⟨"tick", .int 24⟩], selectors := [("f(int24,int256)", 7)], unselected := [] } code
      "spec C { function f(int24 t, int256 d) returns (int24) { ensures tick == t + d; } }"
      = .ok [("f(int24,int256)", ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256),
          ∀ t < 2 ^ 24, ∀ d < 2 ^ 256,
          let r := call code σ caller value 7
            [if t < 2 ^ 23 then t else t + (2 ^ 256 - 2 ^ 24),
             if d < 2 ^ 255 then d else d + (2 ^ 256 - 2 ^ 256)]
          (False → callReverted r = true) ∧ (¬False → ∃ σ', storageAfter r = some σ' ∧
            ∃ res, res < 2 ^ 24 ∧ returnData r = some (UInt256.ofNat
                (if res < 2 ^ 23 then res else res + (2 ^ 256 - 2 ^ 24))).toByteArray ∧
              Ratsol.Math.signedValue 24
                  ((⟨0, 0, 3⟩ : Ratsol.Layout.Field).get (slotWord σ' (.ofNat 0)) : Int).toNat
                = Ratsol.Math.signedValue 24 (t : Int).toNat
                  + Ratsol.Math.signedValue 256 (d : Int).toNat))] := by
  kernel_rfl

-- Several return values are as many words, one after the other.
theorem translate_several (code : Ast.YulContract) :
    translate { contract := "C", vars := [], selectors := [("f()", 7)], unselected := [] } code
      "spec C { function f() returns (uint256 a, bytes4, bool b) { ensures a == 1 && b; } }"
      = .ok [("f()", ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256),
          let r := call code σ caller value 7 []
          (False → callReverted r = true) ∧ (¬False → ∃ σ', storageAfter r = some σ' ∧
            ∃ a, a < 2 ^ 256 ∧ ∃ x, x < 2 ^ 32 ∧ ∃ b, b < 2 ∧
              returnData r = some ((UInt256.ofNat a).toByteArray ++
                ((UInt256.ofNat (2 ^ 224 * x)).toByteArray ++ (UInt256.ofNat b).toByteArray)) ∧
              ((a : Int) = (1 : Nat) ∧ (b : Int) ≠ 0)))] := by
  kernel_rfl

-- `receive` runs on empty calldata, and `fallback` on whatever is left.
theorem translate_unselected (code : Ast.YulContract) :
    translate { contract := "C", vars := [], selectors := [("f()", 7)], unselected := [.receive, .fallback] } code
      "spec C { function f() { } receive() { reverts_if msg.value == 0; } fallback() { } }"
      = .ok [("f()", ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256),
          let r := call code σ caller value 7 []
          (False → callReverted r = true) ∧ (¬False → ∃ σ', storageAfter r = some σ' ∧ True)),
        ("receive()", ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256),
          let r := callWith code σ caller value .empty
          ((value.toNat : Int) = (0 : Nat) → callReverted r = true) ∧
            (¬(value.toNat : Int) = (0 : Nat) → ∃ σ', storageAfter r = some σ' ∧ True)),
        ("fallback()", ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256),
          ∀ calldata : ByteArray, calldata.size < 2 ^ 256 → Unmatched [7] true calldata →
          let r := callWith code σ caller value calldata
          (False → callReverted r = true) ∧ (¬False → ∃ σ', storageAfter r = some σ' ∧ True))] := by
  kernel_rfl

def ledgerIface : Interface :=
  { contract := "C"
    vars := [⟨"m", .mapping .address (.uint 256)⟩, ⟨"t", .uint 256⟩]
    selectors := [("f(uint256)", 7)]
    unselected := [] }

def ledgerText : String := "spec C {
  ghost uint256 paid = 3;
  invariant sum(m) + paid == t;
  function f(uint256 x) {
    ensures t == old(t) + x;
    update paid = paid + x;
  }
}"

def ledgerStatement (code : Ast.YulContract) : Prop :=
  MappingSlotsInjective 2 → ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256) (paid : Int)
    (x : Nat), x < 2 ^ 256 →
    let r := call code σ caller value 7 [x]
    (Ratsol.Ghost.mappingSum (slotWord σ) 0 : Int) + paid = (slotWord σ (.ofNat 1) : Int) →
      (False → callReverted r = true) ∧
      (¬False → ∃ σ', storageAfter r = some σ' ∧
        ((slotWord σ' (.ofNat 1) : Int) = (slotWord σ (.ofNat 1) : Int) + x ∧
          (Ratsol.Ghost.mappingSum (slotWord σ') 0 : Int) + (paid + x) = (slotWord σ' (.ofNat 1) : Int)))

theorem translate_ledger (code : Ast.YulContract) :
    translate ledgerIface code ledgerText = .ok [("f(uint256)", ledgerStatement code)] := by
  kernel_rfl

-- The deployment, for constructor arguments `[s]` with `s` a `uint256`, must leave a state where
-- the invariant holds with `paid` at 3.
theorem init_ledger
    (deploy : AccountAddress → UInt256 → List Nat → Except Yul.Exception (Yul.State × List Literal)) :
    (checkText ledgerIface ledgerText).map (·.initStatement [.uint 256] deploy) = .ok
      (MappingSlotsInjective 2 → ∀ (caller : AccountAddress) (value : UInt256) (s : Nat), s < 2 ^ 256 →
        ∀ σ, storageAfter (deploy caller value [s]) = some σ →
          (Ratsol.Ghost.mappingSum (slotWord σ) 0 : Int) + 3 = (slotWord σ (.ofNat 1) : Int)) := by
  kernel_rfl

-- The hash of a specification is the SHA-256 of its UTF-8 bytes (`printf 'spec C { }' | shasum -a 256`).
#guard specHash "spec C { }" = "e276c718f27d4e037a4474e2a62a5bc9dcdf22f64dfb10b41a42d831b8010a11"

end RatsolTest.Spec.Statement
