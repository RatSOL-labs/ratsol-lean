import RatsolTest.VC.Memory

/-!
# Revert data during symbolic execution

`vc_simp` turns the revert data of `solc`'s `Panic(code)` and `Error("message")` into bytes, on any
memory before them. The two forms below are those of Token's `transfer`: the checked addition's
panic, and the `require` with a message, written at the free memory pointer after a slot
computation. The bytes are then compared with what a statement expects by `decide`.
-/

namespace RatsolTest.VC

open EvmYul Ratsol.Abi

-- `Panic(0x11)`: `mstore(0, shl(224, 0x4e487b71))`, `mstore(4, 0x11)`, `revert(0, 0x24)`
example (k : UInt256) :
    ((((afterSlot k).mstore (.ofNat 0)
      (.ofNat 35408467139433450592217433187231851964531694900788300625387963629091585785856)).mstore
      (.ofNat 4) (.ofNat 17)).evmRevert (.ofNat 0) (.ofNat 36)).H_return = panicData panicOverflow := by
  vc_simp []
  decide

-- `Error("insufficient balance")` at the free memory pointer, `128`: the selector, the offset 32,
-- the length 20 and the message, then `revert(128, 100)`
example (k : UInt256) :
    (((((((afterSlot k).mload (.ofNat 64)).2.mstore (.ofNat 128)
      (.ofNat 3963877391197344453575983046348115674221700746820753546331534351508065746944)).mstore
      (.ofNat 132) (.ofNat 32)).mstore (.ofNat 164) (.ofNat 20)).mstore (.ofNat 196)
      (.ofNat 47687999144296217495830161024900803883598939680655768600309757961416992620544)).evmRevert
      (.ofNat 128) (.ofNat 100)).H_return = errorData (utf8 "insufficient balance") := by
  vc_simp []
  decide

end RatsolTest.VC
