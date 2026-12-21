import Ratsol.Abi.Panic

/-!
# The `Error(string)` error

`require(condition, "message")` reverts with the ABI encoding of the error `Error(string)`: the
selector `0x08c379a0`, then the string as a dynamic argument, which is its offset (32), its length,
and its bytes padded with zeros to a multiple of 32 bytes.

For a message of at most 32 bytes, `solc` 0.8.39's optimized Yul (Token's `transfer`) writes it at
the free memory pointer `memPtr` in four words and reverts with 100 bytes:

```
let memPtr := mload(64)
mstore(memPtr, shl(229, 4594637))
mstore(add(memPtr, 4), 32)
mstore(add(memPtr, 36), length)
mstore(add(memPtr, 68), "message")
revert(memPtr, 100)
```

`shl(229, 4594637)` is the selector shifted to the top 4 bytes of a word, and the message literal
stands for its bytes, left-aligned in a word. `error_H_return` states that these writes, at any
offset and on any memory, make `revert` return the selector and the three words.
-/

namespace Ratsol.Abi

open EvmYul Ratsol.Yul

/-- The selector of `Error(string)`: the first 4 bytes of `keccak256("Error(string)")`. -/
def errorSelector : Nat := 0x08c379a0

/-- The bytes of a string, UTF-8 encoded. -/
def utf8 (s : String) : List UInt8 := s.toUTF8.data.toList

/-- The revert data of `Error(msg)`, for a message of at most 32 bytes: the selector, the offset 32,
the length, and the message padded with zeros to 32 bytes. -/
def errorData (msg : List UInt8) : ByteArray :=
  ⟨(beBytes 4 errorSelector ++ beBytes 32 32 ++ beBytes 32 msg.length ++ msg
    ++ List.replicate (32 - msg.length) 0).toArray⟩

/-- The revert data of `Error("insufficient balance")`, byte by byte (the encoding of
`abi.encodeWithSignature("Error(string)", "insufficient balance")`). -/
example : (errorData (utf8 "insufficient balance")).data.toList = [0x08, 0xc3, 0x79, 0xa0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x14, 0x69, 0x6e, 0x73, 0x75, 0x66, 0x66, 0x69, 0x63, 0x69, 0x65, 0x6e, 0x74, 0x20, 0x62, 0x61, 0x6c, 0x61, 0x6e, 0x63, 0x65, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] := by decide

/-- The selector shifted to the top of a word, as `shl(229, 4594637)` computes it. -/
example : 4594637 * 2 ^ 229 = errorSelector * 2 ^ 224 := by decide

/-- `solc`'s revert with a message: after the four writes from offset `q` on any memory,
`revert(q, 100)` returns the selector, the offset 32, `len` and `word`. -/
theorem error_H_return (ms : MachineState) (q len word : Nat) (hq : q + 100 < 2 ^ 256) :
    (((((ms.mstore (.ofNat q) (.ofNat (errorSelector * 2 ^ 224))).mstore (.ofNat (q + 4)) (.ofNat 32)).mstore
      (.ofNat (q + 36)) (.ofNat len)).mstore (.ofNat (q + 68)) (.ofNat word)).evmRevert (.ofNat q)
      (.ofNat 100)).H_return
      = ⟨(beBytes 4 errorSelector ++ beBytes 32 32 ++ beBytes 32 len ++ beBytes 32 word).toArray⟩ := by
  rw [show ∀ (m : MachineState) a b, (m.evmRevert a b).H_return = (m.evmReturn a b).H_return from
    fun _ _ _ => rfl, evmReturn_H_return]
  -- The first write: the selector, then 28 zero bytes.
  have hw : beBytes 32 (UInt256.ofNat (errorSelector * 2 ^ 224)).toNat
      = beBytes 4 errorSelector ++ beBytes 28 0 := by
    have e1 : (UInt256.ofNat (errorSelector * 2 ^ 224)).toNat / 256 ^ 28 = errorSelector := by
      simp [errorSelector]
    have e2 : beBytes 28 (UInt256.ofNat (errorSelector * 2 ^ 224)).toNat = beBytes 28 0 := by
      rw [← beBytes_mod]; simp [errorSelector]
    rw [show (32 : Nat) = 4 + 28 from rfl, beBytes_add, e1, e2]
  have hc : ∀ x, beBytes 32 (UInt256.ofNat x).toNat = beBytes 32 x := fun x => by
    rw [Ratsol.UInt256.toNat_ofNat]; exact beBytes_mod 32 x
  set m1 := ms.mstore (.ofNat q) (.ofNat (errorSelector * 2 ^ 224))
  obtain ⟨P, R, h1, hP⟩ := mstore_toList_prefix ms q (by omega) (.ofNat (errorSelector * 2 ^ 224))
  rw [hw] at h1
  set m2 := m1.mstore (.ofNat (q + 4)) (.ofNat 32)
  have h2 := mstore_toList_split m1 (q + 4) (by omega) (P ++ beBytes 4 errorSelector) (beBytes 28 0 ++ R)
    (by rw [h1]; simp only [List.append_assoc]) (by simp [hP]) (.ofNat 32)
  set m3 := m2.mstore (.ofNat (q + 36)) (.ofNat len)
  have h3 := mstore_toList_split m2 (q + 36) (by omega)
    (P ++ beBytes 4 errorSelector ++ beBytes 32 (UInt256.ofNat 32).toNat) ((beBytes 28 0 ++ R).drop 32)
    h2 (by simp [hP]) (.ofNat len)
  set m4 := m3.mstore (.ofNat (q + 68)) (.ofNat word)
  have h4 := mstore_toList_split m3 (q + 68) (by omega)
    (P ++ beBytes 4 errorSelector ++ beBytes 32 (UInt256.ofNat 32).toNat ++ beBytes 32 (UInt256.ofNat len).toNat)
    (((beBytes 28 0 ++ R).drop 32).drop 32) h3 (by simp [hP]) (.ofNat word)
  rw [hc, hc, hc] at h4
  rw [show (UInt256.ofNat q).toNat = q from by rw [Ratsol.UInt256.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega),
    show (UInt256.ofNat 100).toNat = 100 from rfl]
  exact readWithPadding_mid m4.memory P
    (beBytes 4 errorSelector ++ beBytes 32 32 ++ beBytes 32 len ++ beBytes 32 word)
    ((((beBytes 28 0 ++ R).drop 32).drop 32).drop 32)
    (by rw [h4]; simp only [List.append_assoc]) q 100 hP (by simp) (by decide) (by decide)

/-- `error_H_return` with `memPtr := mload(64)`, as `solc` writes it, on memory of three words whose
third, the free memory pointer, is `q` (as after a mapping slot computation). -/
theorem error_H_return_at_free_pointer (ms : MachineState) (a b : UInt256) (q len word : Nat)
    (hq : q + 100 < 2 ^ 256)
    (hm : ms.memory = a.toByteArray ++ b.toByteArray ++ (UInt256.ofNat q).toByteArray)
    (ha : ms.activeWords = .ofNat 3) :
    ((((((ms.mload (.ofNat 64)).2.mstore (ms.mload (.ofNat 64)).1 (.ofNat (errorSelector * 2 ^ 224))).mstore
      ((ms.mload (.ofNat 64)).1.add (.ofNat 4)) (.ofNat 32)).mstore
      ((ms.mload (.ofNat 64)).1.add (.ofNat 36)) (.ofNat len)).mstore
      ((ms.mload (.ofNat 64)).1.add (.ofNat 68)) (.ofNat word)).evmRevert (ms.mload (.ofNat 64)).1
      (.ofNat 100)).H_return
      = ⟨(beBytes 4 errorSelector ++ beBytes 32 32 ++ beBytes 32 len ++ beBytes 32 word).toArray⟩ := by
  rw [mload_fst, lookupMemory_word2 ms a b _ hm ha]
  simp only [Ratsol.UInt256.add_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : q + 4 < 2 ^ 256), Nat.mod_eq_of_lt (by omega : q + 36 < 2 ^ 256),
    Nat.mod_eq_of_lt (by omega : q + 68 < 2 ^ 256)]
  exact error_H_return _ q len word hq

end Ratsol.Abi
