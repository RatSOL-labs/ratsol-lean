import EvmYul.MachineStateOps
import Ratsol.Abi.Calldata

/-!
# Memory: `mstore`, `mload`, `return` and `keccak256`

Enough about EVMYulLean's memory for three patterns of `solc`'s output.

- `mstore(p, v)` followed by `return(p, 32)`, when each `mstore` writes at or past the current end
  of memory (as in Owner's getter, which starts from empty memory): the 32 returned bytes are
  `v.toByteArray`, whose value is `v`. `return_word_at_128` states it for the form `solc` emits when
  the call uses no other memory: `mstore(64, 128)`, `mstore(128, v)`, `return(128, 32)`.
- The slot of a mapping entry: `mstore(64, 0x80)` at the start of the call, then `mstore(0, k)`,
  `mstore(32, p)` and `keccak256(0, 64)`. Memory then holds three words, and the lemmas below keep it
  in that form (`write_words_0`, `write_words_32`), so `keccak256(0, 64)` hashes exactly `k` and `p`
  (`read_words_64`). The writes at 0 and 32 land inside memory that already exists.
- The free memory pointer: on memory of three words with three active words, `mload(64)` reads the
  third (`lookupMemory_word2`). Right after the first `mstore(64, x)` that word is `x`
  (`lookupMemory_free_pointer`), and slot computations keep memory at those three words. Getters such as Tally's `total()` write their result
  there, and `return_word_at_free_pointer` covers `solc`'s `mload(64)`, `mstore`, `return` of one
  word after slot computations, as at the end of Token's `transfer`.

For any other memory, `mstore_toList` gives the bytes after `mstore(p, v)` as lists: the old bytes
(padded with zeros up to `p` if memory is shorter) with bytes `p` to `p + 32` replaced by `v`'s
big-endian bytes. `solc`'s panic, `mstore(4, code)`, writes across a word boundary this way, and
`mstore_toList_prefix` and `mstore_toList_split` follow several writes from one offset, as in the
revert data of `require` with a message (`Ratsol.Abi.Error`).

Not covered: writes of other lengths (`mstore8`, `calldatacopy`, ...).

EVMYulLean keeps the byte conversion `toBytes'` and its round-trip lemma private, so they are opened
here with `open private`.
-/

namespace Ratsol.Yul

open EvmYul

open private toBytes' fromBytes'_toBytes' toBytes'_UInt256_le from EvmYul.UInt256

/-- The bytes of `v.toByteArray`: zeros, then `v` big-endian without leading zeros. -/
theorem toByteArray_toList (v : UInt256) :
    v.toByteArray.data.toList
      = List.replicate (32 - (toBytes' v.toNat).length) 0 ++ (toBytes' v.toNat).reverse := by
  simp [UInt256.toByteArray, ffi.ByteArray.zeroesNat, ByteArray.size, BE, toBytesBigEndian]

/-- `UInt256.toByteArray` always gives 32 bytes. -/
theorem size_toByteArray (v : UInt256) : v.toByteArray.size = 32 := by
  have h := toBytes'_UInt256_le v.val.isLt
  have := congrArg List.length (toByteArray_toList v)
  simp only [Array.length_toList, List.length_append, List.length_replicate, List.length_reverse] at this
  show v.toByteArray.data.size = 32
  rw [this]; unfold UInt256.toNat; omega

/-- Reading back a word written as bytes gives the word. -/
theorem uInt256OfByteArray_toByteArray (v : UInt256) : uInt256OfByteArray v.toByteArray = v := by
  show UInt256.ofNat (fromBytes' v.toByteArray.data.toList.reverse) = v
  rw [toByteArray_toList, List.reverse_append, List.reverse_reverse, List.reverse_replicate,
    Ratsol.Abi.fromBytes'_append]
  have hz : ∀ k, fromBytes' (List.replicate k (0 : UInt8)) = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, fromBytes', ih]
  rw [hz, Nat.mul_zero, Nat.add_zero, fromBytes'_toBytes']
  apply Ratsol.UInt256.ext'
  rw [Ratsol.UInt256.val_ofNat]
  exact Nat.mod_eq_of_lt v.val.isLt

/-- Two words with the same bytes are the same word. -/
theorem toByteArray_inj {v w : UInt256} : v.toByteArray = w.toByteArray ↔ v = w :=
  ⟨fun h => by rw [← uInt256OfByteArray_toByteArray v, h, uInt256OfByteArray_toByteArray],
    congrArg _⟩

/-- Writing a 32-byte word at or past the end of memory: the gap is filled with zeros. -/
theorem write_past_end (src dest : ByteArray) (addr : Nat) (hs : src.size = 32) (hd : dest.size ≤ addr) :
    src.write 0 dest addr 32 = dest ++ ffi.ByteArray.zeroesNat (addr - dest.size) ++ src := by
  unfold ByteArray.write
  simp only [show (32 : Nat) ≠ 0 by decide, ite_false, hs, show ¬ (0 ≥ 32) by decide]
  have hs' : src.data.size = 32 := hs
  have hd' : dest.data.size ≤ addr := hd
  rw [ByteArray.ext_iff, ← Array.toList_inj]
  simp only [ByteArray.copySlice, ByteArray.data_append, ffi.ByteArray.zeroesNat, ByteArray.size]
  have hd'' : dest.size ≤ addr := hd
  have hl : dest.data.toList.length = dest.size := Array.length_toList
  simp only [Array.toList_append, List.append_assoc]
  simp [hs', List.take_of_length_le (show dest.data.toList.length ≤ addr by omega),
    show dest.size + (addr - dest.size) - (addr + 32) = 0 by omega,
    show addr - dest.size - (addr + 32 - dest.size) = 0 by omega,
    List.take_of_length_le (show src.data.toList.length ≤ 32 by simp [hs'])]

/-- Reading the last 32 bytes. -/
theorem readWithPadding_append (a b : ByteArray) (p : Nat) (ha : a.size = p) (hb : b.size = 32) :
    (a ++ b).readWithPadding p 32 = b := by
  subst ha
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  rw [ByteArray.ext_iff]
  simp [ByteArray.size_append, hb, ffi.ByteArray.zeroesNat]

theorem size_zeroesNat (n : Nat) : (ffi.ByteArray.zeroesNat n).size = n := by
  simp [ffi.ByteArray.zeroesNat, ByteArray.size]

/-- `mstore(p, v)` at or past the end of memory appends zeros up to `p`, then `v`'s 32 bytes. -/
theorem mstore_memory (ms : MachineState) (p v : UInt256) (h : ms.memory.size ≤ p.toNat) :
    (ms.mstore p v).memory = ms.memory ++ ffi.ByteArray.zeroesNat (p.toNat - ms.memory.size) ++ v.toByteArray :=
  write_past_end _ _ _ (size_toByteArray v) h

/-- `return(p, s)` sets the return data to `s` bytes of memory from `p`. -/
theorem evmReturn_H_return (ms : MachineState) (p s : UInt256) :
    (ms.evmReturn p s).H_return = ms.memory.readWithPadding p.toNat s.toNat := rfl

/-! ## Writes inside existing memory, and `keccak256` -/

/-- Writing a 32-byte word over the 32 bytes that follow a prefix of size `p`. -/
theorem write_inside (src a b c : ByteArray) (p : Nat) (hs : src.size = 32) (ha : a.size = p)
    (hb : b.size = 32) :
    src.write 0 (a ++ b ++ c) p 32 = a ++ src ++ c := by
  obtain ⟨⟨ls⟩⟩ := src; obtain ⟨⟨la⟩⟩ := a
  obtain ⟨⟨lb⟩⟩ := b; obtain ⟨⟨lc⟩⟩ := c
  simp only [ByteArray.size, List.size_toArray] at hs ha hb
  subst ha
  unfold ByteArray.write
  simp only [ByteArray.size, ByteArray.copySlice, ffi.ByteArray.zeroesNat, ByteArray.data_append,
    List.size_toArray, Array.size_append, hs, hb]
  rw [ByteArray.ext_iff, ← Array.toList_inj]
  have e1 : la.length - (la.length + 32 + lc.length) = 0 := by omega
  have e2 : la.length + 32 + lc.length - (la.length + 32) = lc.length := by omega
  simp [List.drop_append, hb, e1, e2, List.take_of_length_le, hs]

/-- Reading `n` bytes from 0 when memory starts with exactly those `n` bytes. -/
theorem readWithPadding_prefix (a c : ByteArray) (n : Nat) (ha : a.size = n) (hn : n < 2 ^ 64) :
    (a ++ c).readWithPadding 0 n = a := by
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  have hn' : ¬ (n ≥ 2 ^ 64) := by omega
  simp only [hn', ite_false]
  by_cases h0 : n = 0
  · subst h0
    have : a = .empty := by
      rw [ByteArray.ext_iff]; exact Array.eq_empty_of_size_eq_zero ha
    subst this
    by_cases hc : 0 ≥ (ByteArray.empty ++ c).size
    · simp [ffi.ByteArray.zeroesNat]; rfl
    · simp only [hc, ite_false, Nat.zero_le, Nat.min_eq_left, Nat.zero_add, ByteArray.extract_same]
      simp [ffi.ByteArray.zeroesNat]; rfl
  · have hsz : ¬ (0 ≥ (a ++ c).size) := by rw [ByteArray.size_append]; omega
    have hmin : min n (a ++ c).size = n := by rw [ByteArray.size_append]; omega
    simp only [hsz, ite_false, hmin, Nat.zero_add]
    have he : (a ++ c).extract 0 n = a := by
      rw [ByteArray.ext_iff, ByteArray.data_extract, ByteArray.data_append]
      rw [Array.extract_append, Array.extract_eq_self_of_le (by rw [← ha]; rfl)]
      have ha2 : a.data.size = n := ha
      simp [ha2]
    rw [he, ha]
    simp only [Nat.sub_self, ffi.ByteArray.zeroesNat, Array.replicate_zero]
    exact ByteArray.append_empty

/-- The zero word is 32 zero bytes. -/
theorem toByteArray_zero : (UInt256.ofNat 0).toByteArray = ffi.ByteArray.zeroesNat 32 := by
  rw [ByteArray.ext_iff, ← Array.toList_inj, toByteArray_toList]
  simp [toBytes', ffi.ByteArray.zeroesNat]

/-- `mstore(p, v)` writes `v`'s 32 bytes at `p`. -/
theorem mstore_memory_eq (ms : MachineState) (p v : UInt256) :
    (ms.mstore p v).memory = v.toByteArray.write 0 ms.memory p.toNat 32 := rfl

/-- A word's 32 bytes are its big-endian bytes, as in the ABI encoding (`Ratsol.Abi.beBytes`). -/
theorem toByteArray_toList_beBytes (v : UInt256) :
    v.toByteArray.data.toList = Ratsol.Abi.beBytes 32 v.toNat := by
  have hl : v.toByteArray.data.toList.length = 32 := by
    rw [Array.length_toList]; exact size_toByteArray v
  have hlt := Ratsol.Abi.fromBytes'_lt v.toByteArray.data.toList.reverse
  rw [List.length_reverse, hl] at hlt
  have hval : fromBytes' v.toByteArray.data.toList.reverse = v.toNat := by
    have h := congrArg UInt256.toNat (uInt256OfByteArray_toByteArray v)
    rw [← h]
    show _ = (UInt256.ofNat (fromBytes' v.toByteArray.data.toList.reverse)).toNat
    rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have := Ratsol.Abi.fromBytes'_inj v.toByteArray.data.toList.reverse
    (Ratsol.Abi.beBytes 32 v.toNat).reverse
    (by rw [List.length_reverse, List.length_reverse, hl, Ratsol.Abi.length_beBytes])
    (by rw [hval, Ratsol.Abi.fromBytes'_reverse_beBytes, Nat.mod_eq_of_lt]; exact v.val.isLt)
  simpa using this

/-- Writing a 32-byte word at `addr`, at any position: memory is padded with zeros up to `addr` if
it is shorter, then bytes `addr` to `addr + 32` are replaced. -/
theorem write_word_toList (src dest : ByteArray) (addr : Nat) (hs : src.size = 32) :
    (src.write 0 dest addr 32).data.toList
      = (dest.data.toList ++ List.replicate (addr - dest.size) 0).take addr ++ src.data.toList
        ++ (dest.data.toList ++ List.replicate (addr - dest.size) 0).drop (addr + 32) := by
  obtain ⟨⟨ls⟩⟩ := src; obtain ⟨⟨ld⟩⟩ := dest
  simp only [ByteArray.size, List.size_toArray] at hs
  unfold ByteArray.write
  simp only [ByteArray.size, ByteArray.copySlice, ffi.ByteArray.zeroesNat, ByteArray.data_append,
    List.size_toArray, Array.size_append, hs, show (32 : Nat) ≠ 0 by decide, ite_false,
    show ¬ (0 ≥ 32) by decide]
  simp [List.take_of_length_le, hs]
  by_cases h : addr ≤ ld.length
  · have e1 : addr - ld.length = 0 := by omega
    simp only [e1, List.replicate_zero, List.append_nil, List.nil_append, Nat.zero_sub, Nat.add_zero]
    rw [List.take_of_length_le (l := List.drop (addr + 32) ld) (by simp)]
  · have e1 : (ld ++ List.replicate (addr - ld.length) 0).length = addr := by simp; omega
    have e2 : addr - ld.length - (addr + 32 - ld.length) = 0 := by omega
    rw [List.take_of_length_le (l := ld) (by omega),
      List.take_of_length_le (l := ld ++ List.replicate (addr - ld.length) 0) (by omega),
      List.drop_eq_nil_of_le (show ld.length ≤ addr + 32 by omega),
      List.drop_eq_nil_of_le (show (ld ++ List.replicate (addr - ld.length) 0).length ≤ addr + 32 by
        omega), e2]
    simp

/-- The bytes of memory after `mstore(p, v)`, for any memory. -/
theorem mstore_toList (ms : MachineState) (p v : UInt256) :
    (ms.mstore p v).memory.data.toList
      = (ms.memory.data.toList ++ List.replicate (p.toNat - ms.memory.size) 0).take p.toNat
        ++ Ratsol.Abi.beBytes 32 v.toNat
        ++ (ms.memory.data.toList ++ List.replicate (p.toNat - ms.memory.size) 0).drop (p.toNat + 32) := by
  rw [mstore_memory_eq, write_word_toList _ _ _ (size_toByteArray v), toByteArray_toList_beBytes]

/-- `keccak256(p, s)` hashes `s` bytes of memory from `p`. -/
theorem keccak256_fst (ms : MachineState) (p s : UInt256) :
    (ms.keccak256 p s).1
      = .ofNat (fromByteArrayBigEndian (ffi.KEC (ms.memory.readWithPadding p.toNat s.toNat))) := rfl

/-- `keccak256` leaves memory as it is. -/
theorem keccak256_memory (ms : MachineState) (p s : UInt256) : (ms.keccak256 p s).2.memory = ms.memory := rfl

/-- `mstore(64, x)` on empty memory: two zero words, then `x`. -/
theorem write_empty_64 (x : UInt256) :
    x.toByteArray.write 0 (ByteArray.mk #[]) 64 32
      = (UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 0).toByteArray ++ x.toByteArray := by
  rw [write_past_end _ _ _ (size_toByteArray x) (by decide), toByteArray_zero]
  rw [ByteArray.ext_iff, ← Array.toList_inj]
  simp [ffi.ByteArray.zeroesNat, ByteArray.size]

/-- Memory after the free memory pointer is set, as every call starts: `mstore(64, 128)` on empty
memory. -/
theorem free_pointer_memory (ms : MachineState) (h : ms.memory = .mk #[]) :
    (ms.mstore (.ofNat 64) (.ofNat 128)).memory
      = (UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 128).toByteArray := by
  rw [mstore_memory_eq, h]; exact write_empty_64 _

/-- Three words are 96 bytes. -/
theorem size_three_words (a b c : UInt256) : (a.toByteArray ++ b.toByteArray ++ c.toByteArray).size = 96 := by
  simp [ByteArray.size_append, size_toByteArray]

/-- `mstore(0, v)` on three words replaces the first. -/
theorem write_words_0 (v a b c : UInt256) :
    v.toByteArray.write 0 (a.toByteArray ++ b.toByteArray ++ c.toByteArray) 0 32
      = v.toByteArray ++ b.toByteArray ++ c.toByteArray := by
  have h := write_inside v.toByteArray .empty a.toByteArray (b.toByteArray ++ c.toByteArray) 0
    (size_toByteArray v) rfl (size_toByteArray a)
  simp only [ByteArray.empty_append] at h
  simp only [ByteArray.append_assoc]
  exact h

/-- `mstore(32, v)` on three words replaces the second. -/
theorem write_words_32 (v a b c : UInt256) :
    v.toByteArray.write 0 (a.toByteArray ++ b.toByteArray ++ c.toByteArray) 32 32
      = a.toByteArray ++ v.toByteArray ++ c.toByteArray :=
  write_inside _ _ _ _ 32 (size_toByteArray v) (size_toByteArray a) (size_toByteArray b)

/-- `keccak256(0, 64)` on three words hashes the first two. -/
theorem read_words_64 (a b c : UInt256) :
    (a.toByteArray ++ b.toByteArray ++ c.toByteArray).readWithPadding 0 64
      = a.toByteArray ++ b.toByteArray :=
  readWithPadding_prefix _ _ 64 (by rw [ByteArray.size_append, size_toByteArray, size_toByteArray])
    (by decide)

/-! ## `mload` of the free memory pointer -/

theorem toList_loop (bs : ByteArray) : ∀ (k i : Nat) (r : List UInt8), bs.size - i = k → i ≤ bs.size →
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i
  | 0, i, r, hk, hi => by
    rw [ByteArray.toList.loop]
    have h : ¬ i < bs.size := by omega
    have h' : bs.data.toList.length ≤ i := by rw [Array.length_toList]; show bs.size ≤ i; omega
    simp [h, List.drop_eq_nil_of_le h']
  | k + 1, i, r, hk, hi => by
    rw [ByteArray.toList.loop]
    have h : i < bs.size := by omega
    have h' : i < bs.data.toList.length := by rw [Array.length_toList]; exact h
    simp only [h, ite_true]
    rw [toList_loop bs k (i + 1) _ (by omega) (by omega), List.drop_eq_getElem_cons h']
    simp [ByteArray.get!, h]

/-- `ByteArray.toList`, which `fromByteArrayBigEndian` uses, is the list of the bytes. -/
theorem toList_eq_data (bs : ByteArray) : bs.toList = bs.data.toList := by
  show ByteArray.toList.loop bs 0 [] = _
  simpa using toList_loop bs _ 0 [] rfl (Nat.zero_le _)

/-- Reading a word's bytes big-endian gives the word back. -/
theorem fromByteArrayBigEndian_toByteArray (v : UInt256) :
    UInt256.ofNat (fromByteArrayBigEndian v.toByteArray) = v := by
  rw [fromByteArrayBigEndian, fromBytesBigEndian, Function.comp_apply, toList_eq_data]
  exact uInt256OfByteArray_toByteArray v

/-- `mstore` makes the active memory cover the written word. -/
theorem mstore_activeWords (ms : MachineState) (p v : UInt256) :
    (ms.mstore p v).activeWords = .ofNat (MachineState.M ms.activeWords.toNat p.toNat 32) := rfl

/-- `mload(64)` on memory of three words, with three active words, reads the third. -/
theorem lookupMemory_word2 (ms : MachineState) (a b c : UInt256)
    (hm : ms.memory = a.toByteArray ++ b.toByteArray ++ c.toByteArray) (ha : ms.activeWords = .ofNat 3) :
    ms.lookupMemory (.ofNat 64) = c := by
  have h64 : (a.toByteArray ++ b.toByteArray).size = 64 := by simp [ByteArray.size_append, size_toByteArray]
  unfold MachineState.lookupMemory
  rw [hm, ha]
  split
  · next h =>
    rw [ByteArray.size_append, h64, size_toByteArray] at h
    exact absurd h (by decide)
  · dsimp only
    rw [show (UInt256.ofNat 64).toNat = 64 from rfl, readWithPadding_append _ _ 64 h64 (size_toByteArray c)]
    exact fromByteArrayBigEndian_toByteArray c

/-- `solc`'s free memory pointer: every call starts with `mstore(64, x)` on empty memory, and a later
`mload(64)` (with no other memory operation in between) reads `x` back. -/
theorem lookupMemory_free_pointer (ms : MachineState) (x : UInt256) (hm : ms.memory = .mk #[])
    (ha : ms.activeWords = .ofNat 0) : (ms.mstore (.ofNat 64) x).lookupMemory (.ofNat 64) = x :=
  lookupMemory_word2 _ (.ofNat 0) (.ofNat 0) x (by rw [mstore_memory_eq, hm]; exact write_empty_64 x)
    (by rw [mstore_activeWords, ha]; rfl)

/-! ## Several writes from one offset -/

/-- After `mstore(q, v)` on any memory, the memory is some `q` bytes, `v`'s 32 bytes, then the rest. -/
theorem mstore_toList_prefix (ms : MachineState) (q : Nat) (hq : q < 2 ^ 256) (v : UInt256) :
    ∃ P R : List UInt8, (ms.mstore (.ofNat q) v).memory.data.toList = P ++ Ratsol.Abi.beBytes 32 v.toNat ++ R
      ∧ P.length = q := by
  refine ⟨_, _, mstore_toList ms (.ofNat q) v, ?_⟩
  rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt hq, List.length_take, List.length_append,
    List.length_replicate]
  have : ms.memory.data.toList.length = ms.memory.size := by rw [Array.length_toList]; rfl
  omega

/-- `mstore(q, v)` on memory whose first `q` bytes are `P`: `v`'s 32 bytes replace the next 32. -/
theorem mstore_toList_split (ms : MachineState) (q : Nat) (hq : q < 2 ^ 256) (P R : List UInt8)
    (h : ms.memory.data.toList = P ++ R) (hP : P.length = q) (v : UInt256) :
    (ms.mstore (.ofNat q) v).memory.data.toList = P ++ Ratsol.Abi.beBytes 32 v.toNat ++ R.drop 32 := by
  subst hP
  have hs : P.length ≤ ms.memory.size := by
    show P.length ≤ ms.memory.data.size
    rw [← Array.length_toList, h, List.length_append]; omega
  rw [mstore_toList, Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt hq, h,
    show P.length - ms.memory.size = 0 by omega, List.replicate_zero, List.append_nil,
    List.take_left, ← List.drop_drop, List.drop_left]

/-- Reading `n` bytes from `q` in memory whose bytes are `P ++ D ++ C`, with `P` of length `q` and `D`
of length `n > 0`, gives `D`. -/
theorem readWithPadding_mid (mem : ByteArray) (P D C : List UInt8) (h : mem.data.toList = P ++ D ++ C)
    (q n : Nat) (hP : P.length = q) (hD : D.length = n) (hn0 : 0 < n) (hn : n < 2 ^ 64) :
    mem.readWithPadding q n = ⟨D.toArray⟩ := by
  have hs : mem.size = P.length + D.length + C.length := by
    show mem.data.size = _
    rw [← Array.length_toList, h, List.length_append, List.length_append]
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  have hn' : ¬ (n ≥ 2 ^ 64) := by omega
  have hq' : ¬ (q ≥ mem.size) := by omega
  have hmin : min n mem.size = n := by omega
  simp only [hn', hq', ite_false, hmin]
  have he : mem.extract q (q + n) = ⟨D.toArray⟩ := by
    subst hP hD
    rw [ByteArray.ext_iff, ByteArray.data_extract, ← Array.toList_inj, Array.toList_extract, h,
      List.extract_eq_take_drop, show P.length + D.length - P.length = D.length by omega,
      List.append_assoc, List.drop_left, List.take_left]
  rw [he]
  have hsz : (ByteArray.mk D.toArray).size = n := by simp [ByteArray.size, hD]
  rw [hsz, Nat.sub_self]
  simp only [ffi.ByteArray.zeroesNat, Array.replicate_zero]
  exact ByteArray.append_empty

/-! ## Returning one word at the free memory pointer -/

/-- `keccak256` makes the active memory cover the hashed range. -/
theorem keccak256_activeWords (ms : MachineState) (p s : UInt256) :
    (ms.keccak256 p s).2.activeWords = .ofNat (MachineState.M ms.activeWords.toNat p.toNat s.toNat) := rfl

/-- The value `mload(p)` reads. -/
theorem mload_fst (ms : MachineState) (p : UInt256) : (ms.mload p).1 = ms.lookupMemory p := rfl

/-- `mload` leaves memory as it is. -/
theorem mload_memory (ms : MachineState) (p : UInt256) : (ms.mload p).2.memory = ms.memory := rfl

/-- `solc`'s return of one word: `let memPos := mload(64)`, `mstore(memPos, v)`, `return(memPos, 32)`,
from memory of three words whose third, the free memory pointer, is `q ≥ 96` (as after a mapping
slot computation): the call returns `v`'s 32 bytes. -/
theorem return_word_at_free_pointer (ms : MachineState) (a b : UInt256) (q : Nat) (hq96 : 96 ≤ q)
    (hq : q < 2 ^ 64) (hm : ms.memory = a.toByteArray ++ b.toByteArray ++ (UInt256.ofNat q).toByteArray)
    (ha : ms.activeWords = .ofNat 3) (v : UInt256) :
    (((ms.mload (.ofNat 64)).2.mstore (ms.mload (.ofNat 64)).1 v).evmReturn (ms.mload (.ofNat 64)).1
      (.ofNat 32)).H_return = v.toByteArray := by
  have hsz : ms.memory.size = 96 := by rw [hm]; simp [ByteArray.size_append, size_toByteArray]
  have hqn : (UInt256.ofNat q).toNat = q := by
    rw [Ratsol.UInt256.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [mload_fst, lookupMemory_word2 ms a b _ hm ha, evmReturn_H_return,
    mstore_memory _ _ _ (by rw [mload_memory, hsz, hqn]; exact hq96), mload_memory, hqn]
  exact readWithPadding_append _ _ q (by simp [ByteArray.size_append, size_zeroesNat, hsz]; omega)
    (size_toByteArray v)

/-- `solc`'s return of one word when the call uses no other memory: `mstore(64, 128)` on empty
memory at the start, then `mstore(128, v)` and `return(128, 32)` (`128` is where `solc`'s free
memory starts): the call returns `v`'s 32 bytes. -/
theorem return_word_at_128 (ms : MachineState) (h : ms.memory = .mk #[]) (v : UInt256) :
    (((ms.mstore (.ofNat 64) (.ofNat 128)).mstore (.ofNat 128) v).evmReturn (.ofNat 128)
      (.ofNat 32)).H_return = v.toByteArray := by
  rw [evmReturn_H_return,
    mstore_memory _ _ _ (by rw [free_pointer_memory _ h, size_three_words]; decide),
    free_pointer_memory _ h]
  exact readWithPadding_append _ _ 128
    (by simp [ByteArray.size_append, size_toByteArray, size_zeroesNat]) (size_toByteArray _)

end Ratsol.Yul
