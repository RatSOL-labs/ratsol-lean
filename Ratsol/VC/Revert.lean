import Ratsol.Abi.Error

/-!
# Revert data during symbolic execution

`solc` reverts with data in two fixed ways in the examples: `Panic(code)`, written at offset 0
(`Ratsol.Abi.panic_H_return`), and `Error("message")`, written at the free memory pointer
(`Ratsol.Abi.error_H_return`). The lemmas here state the same in the form `vc_simp` leaves the state
in, so it rewrites the revert data of a call to bytes:

* the offsets and words are literals by then (`132` for `q + 4`, the selector shifted to the top of a
  word as one number), so each is a variable with an equation as a side condition, which `decide`
  proves. The selector's word is one number there, not `panicSelector * 2 ^ 224`: for the word of a
  custom error with one argument, which has the same layout as `Panic(code)`, `simp` would not come to
  an end on that product;
* the revert data is then a closed term, and so is what a statement compares it with
  (`errorData (utf8 "…")`, `panicData panicOverflow`): `vc_leaf` decides the comparison.
-/

namespace Ratsol.VC

open EvmYul Ratsol.Abi Ratsol.Yul

/-- `Error(string)` with a message of at most 32 bytes, written at offset `q`: `revert(q, 100)`
    returns the selector, the offset 32, `len` and `word`. -/
theorem error_revert_H_return (ms : MachineState) (q q4 q36 q68 s len word : Nat)
    (hs : s = 3963877391197344453575983046348115674221700746820753546331534351508065746944)
    (h4 : q4 = q + 4) (h36 : q36 = q + 36) (h68 : q68 = q + 68)
    (hq : q + 100 < 2 ^ 256) :
    (((((ms.mstore (.ofNat q) (.ofNat s)).mstore (.ofNat q4) (.ofNat 32)).mstore (.ofNat q36)
      (.ofNat len)).mstore (.ofNat q68) (.ofNat word)).evmRevert (.ofNat q) (.ofNat 100)).H_return
      = ⟨(beBytes 4 errorSelector ++ beBytes 32 32 ++ beBytes 32 len ++ beBytes 32 word).toArray⟩ := by
  subst hs h4 h36 h68
  rw [show 3963877391197344453575983046348115674221700746820753546331534351508065746944
    = errorSelector * 2 ^ 224 by decide]
  exact error_H_return ms q len word hq

/-- `Panic(code)`: after `mstore(0, shl(224, 0x4e487b71))` and `mstore(4, code)`,
    `revert(0, 0x24)` returns `panicData code`. -/
theorem panic_revert_H_return (ms : MachineState) (s code : Nat)
    (hs : s = 35408467139433450592217433187231851964531694900788300625387963629091585785856) :
    (((ms.mstore (.ofNat 0) (.ofNat s)).mstore (.ofNat 4) (.ofNat code)).evmRevert (.ofNat 0)
      (.ofNat 36)).H_return = panicData code := by
  subst hs
  rw [show 35408467139433450592217433187231851964531694900788300625387963629091585785856
    = panicSelector * 2 ^ 224 by decide]
  exact panic_H_return ms code

end Ratsol.VC
