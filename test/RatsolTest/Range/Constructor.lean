import RatsolTest.Range.Code
import Ratsol

/-!
# Range example: the constructor

The theorems run Range's creation code (`rangeCreation`, read from the same `irOptimized` snapshot
as the runtime code) on `solc`'s creation bytecode followed by the constructor argument `start`, for
any caller and any `start`: the deployment `Ratsol.Yul.deployStateWith` describes.

`codesize()`, `datasize` and `dataoffset` read the numbers `rangeObjects` gives; that they are the
ones `Ratsol.Yul.solcObjects` takes from `solc`'s bytecode is checked by the kernel
(`rangeObjects_read`).
-/

namespace RatsolTest.Range

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Yul

/-- The data objects of Range's creation code: `Range_84` is the whole creation bytecode, and
    `Range_84_deployed`, the runtime object, its last 653 bytes. -/
def rangeObjects : List DataObject :=
  [⟨.ofNat (0x52616e67655f3834 * 2 ^ 192), .ofNat 0, .ofNat 804⟩,
   ⟨.ofNat (0x52616e67655f38345f6465706c6f796564 * 2 ^ 120), .ofNat 151, .ofNat 653⟩]

theorem rangeCreationBytes_size : rangeCreationBytes.size = 804 := by kernel_rfl

theorem rangeRuntimeBytes_size : rangeRuntimeBytes.size = 653 := by kernel_rfl

/-- The runtime object is the end of the creation bytecode. -/
theorem rangeRuntimeBytes_extract : rangeCreationBytes.extract 151 804 = rangeRuntimeBytes := by
  kernel_rfl

/-- The names of the creation object and of the runtime object in Range's `irOptimized` output. -/
private theorem rangeObject_names :
    (do let o ← readObject rangeYul; return (o.name, (← o.deployed).name))
      = Except.ok (ε := String) ("Range_84", "Range_84_deployed") := by kernel_rfl

/-- `creationObjects` on Range's bytecode, from the sizes and `rangeRuntimeBytes_extract`. -/
private theorem rangeCreationObjects :
    creationObjects "Range_84" "Range_84_deployed" rangeCreationBytes rangeRuntimeBytes
      = .ok rangeObjects := by
  have hc : nameWord "Range_84" = .ok (.ofNat (0x52616e67655f3834 * 2 ^ 192)) := by kernel_rfl
  have hr : nameWord "Range_84_deployed"
      = .ok (.ofNat (0x52616e67655f38345f6465706c6f796564 * 2 ^ 120)) := by kernel_rfl
  unfold creationObjects
  simp only [rangeCreationBytes_size, rangeRuntimeBytes_size, show 804 - 653 = 151 from rfl,
    rangeRuntimeBytes_extract, beq_self_eq_true, hc, hr]
  rfl

/-- Checked in two parts: one `kernel_rfl` over all of `solcObjects` compares the 653 bytes of
    the runtime object inside `creationObjects` and needs more than 10 GB, where
    `rangeRuntimeBytes_extract` does not. -/
theorem rangeObjects_read :
    solcObjects rangeYul rangeCreationBytes rangeRuntimeBytes = .ok rangeObjects := by
  have h := rangeObject_names
  unfold solcObjects
  cases hr : readObject rangeYul with
  | error e => rw [hr] at h; cases h
  | ok o =>
    rw [hr] at h
    cases hd : o.deployed with
    | error e => simp [hd, bind, Except.bind] at h
    | ok d =>
      simp only [hd, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      simp only [bind, Except.bind, hd, h.1, h.2]
      exact rangeCreationObjects

/-- Range deployed by `caller` with `value` wei and the constructor argument `start`, one word. -/
def rangeDeploy (caller : AccountAddress) (value start : UInt256) :
    Except Yul.Exception (Yul.State × List EvmYul.Literal) :=
  callDispatcher 100 .none
    (deployStateWith rangeCreation (rangeCreationBytes ++ start.toByteArray) rangeObjects caller value)

end RatsolTest.Range
