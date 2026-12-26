import RatsolTest.Diff.Syntax
import Ratsol.Yul.Harness

/-!
# Differential test cases: one Yul program, one transaction

A `DiffCase` is a Yul program (written with `<yul ... >` and `<yulf ... >`, so its source text is
kept) and one call to it. `DiffCase.toJson` runs the call on EVMYulLean's interpreter and records
the outcome together with the program text and the transaction, for the EVM side in `difftest/`.
-/

namespace RatsolTest.Diff

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Yul Lean

/-- The call made to the program. The contract lives at `Ratsol.Yul.contractAddr` (`0xC0DE`). -/
structure Tx where
  caller : Nat := 0xCA11E2
  value : Nat := 0
  calldata : ByteArray := .empty
  /-- Storage slots set before the call, as (slot, value). -/
  storage : List (Nat × Nat) := []

structure DiffCase where
  name : String
  code : YulSrc Stmt
  functions : List YulFun := []
  tx : Tx := {}

namespace DiffCase

/-- The whole program as one Yul block: the code block followed by the function definitions. -/
def yulText (c : DiffCase) : String :=
  "{\n" ++ c.code.text ++ "\n" ++ "\n".intercalate (c.functions.map (·.text)) ++ "\n}\n"

def contract (c : DiffCase) : YulContract :=
  { dispatcher := c.code.ast
    functions := c.functions.foldl (fun m f => m.insert f.name f.ast) ∅ }

def initialStorage (c : DiffCase) : Storage :=
  c.tx.storage.foldl (fun σ (k, v) => σ.insert (.ofNat k) (.ofNat v)) ∅

/-- Fuel for the interpreter: large enough for every case, small enough to stop a runaway loop. -/
def fuel : Nat := 100000

def run (c : DiffCase) : Except Yul.Exception (Yul.State × List Ast.Literal) :=
  callDispatcher fuel .none
    (txStateWith c.contract c.initialStorage (AccountAddress.ofUInt256 (.ofNat c.tx.caller))
      (.ofNat c.tx.value) c.tx.calldata)

end DiffCase

def hexNat (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def hexBytes (b : ByteArray) : String :=
  "0x" ++ String.join (b.toList.map fun x =>
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    if s.length = 1 then "0" ++ s else s)

/-- Non-zero storage slots of the contract, as JSON pairs of hex strings. -/
def storageJson (s : Yul.State) : Json :=
  match s.toSharedState.accountMap.find? contractAddr with
  | none => Json.null
  | some acc =>
    Json.arr <| acc.storage.toList.toArray.filterMap fun (k, v) =>
      if v.toNat = 0 then none else some (Json.arr #[hexNat k.toNat, hexNat v.toNat])

/-- What EVMYulLean says the call does, including the revert data of a call that reverts. -/
def outcomeJson : Except Yul.Exception (Yul.State × List Ast.Literal) → Json
  | .error (.YulHalt s _) =>
    Json.mkObj [("status", "success"), ("returndata", hexBytes s.toSharedState.H_return),
      ("storage", storageJson s)]
  | .ok (s, _) =>
    Json.mkObj [("status", "success"), ("returndata", hexBytes s.toSharedState.H_return),
      ("storage", storageJson s)]
  | .error e =>
    match revertData (.error e) with
    | some d => Json.mkObj [("status", "revert"), ("returndata", hexBytes d)]
    | none => Json.mkObj [("status", s!"error: {repr e}")]

def DiffCase.toJson (c : DiffCase) : Json :=
  Json.mkObj
    [ ("name", c.name)
    , ("yul", c.yulText)
    , ("caller", hexNat c.tx.caller)
    , ("value", hexNat c.tx.value)
    , ("calldata", hexBytes c.tx.calldata)
    , ("storage", Json.arr (c.tx.storage.toArray.map fun (k, v) => Json.arr #[hexNat k, hexNat v]))
    , ("lean", outcomeJson c.run) ]

end RatsolTest.Diff
