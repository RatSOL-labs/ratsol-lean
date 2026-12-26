import EvmYul.Wheels
import EvmYul.UInt256
import Ratsol.Yul.UInt256

/-!
# Calldata encoding

Static ABI encoding of a call: a 4-byte function selector followed by one 32-byte big-endian word per
argument. Only static `uint256`/`address`-like arguments are covered so far.

For a call with one argument, the lemmas below give what the Yul dispatcher reads, for any argument
`n`: `calldatasize()` is 36, `calldataload(4)` is `n` (modulo `2 ^ 256`), and
`shr(224, calldataload(0))` is the selector (the first word also holds the argument's top 28 bytes).
There are lemmas for two arguments, and for any number of three or more (`calldataload_arg_more`).

For any calldata of at least 4 bytes, `selector_eq` gives `shr(224, calldataload(0))` as
`selectorOf`, its first 4 bytes.
-/

namespace Ratsol.Abi

open EvmYul

/-- Big-endian bytes of `n`, `len` bytes long (`n` is taken modulo `256 ^ len`). -/
def beBytes (len n : Nat) : List UInt8 :=
  (List.range len).reverse.map (fun i => UInt8.ofNat (n / 256 ^ i % 256))

/-- Calldata for a call to the function with `selector`, with static arguments `args`. -/
def calldataOf (selector : Nat) (args : List Nat) : ByteArray :=
  ⟨⟨beBytes 4 selector ++ (args.map (beBytes 32)).flatten⟩⟩

/-- The function selector of calldata `cd` with at least 4 bytes: its first 4 bytes, big-endian. -/
def selectorOf (cd : ByteArray) : Nat := fromBytes' (cd.data.toList.take 4).reverse

/-! ## Bytes and their values -/

@[simp] theorem length_beBytes (len n : Nat) : (beBytes len n).length = len := by
  simp [beBytes]

/-- Little-endian view of `beBytes`. -/
theorem reverse_beBytes (len n : Nat) :
    (beBytes len n).reverse = (List.range len).map (fun i => UInt8.ofNat (n / 256 ^ i % 256)) := by
  simp [beBytes]

theorem fromBytes'_reverse_beBytes (len n : Nat) :
    fromBytes' (beBytes len n).reverse = n % 256 ^ len := by
  rw [reverse_beBytes]
  induction len generalizing n with
  | zero => simp [fromBytes', Nat.mod_one]
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, fromBytes', List.map_map]
    have hf : ((fun i => UInt8.ofNat (n / 256 ^ i % 256)) ∘ Nat.succ)
        = fun i => UInt8.ofNat (n / 256 / 256 ^ i % 256) := by
      funext i; simp [Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
    have h0 : (UInt8.ofNat (n / 256 ^ 0 % 256)).toFin.val = n % 256 := by
      simp [UInt8.ofNat, UInt8.toFin]
    rw [hf, ih (n / 256), h0,
      show (256 : Nat) ^ (k + 1) = 256 * 256 ^ k by rw [Nat.pow_succ, Nat.mul_comm], Nat.mod_mul]
    rfl

/-- The first `a` of `a + b` big-endian bytes are the bytes of `n / 256 ^ b`. -/
theorem beBytes_add (a b n : Nat) : beBytes (a + b) n = beBytes a (n / 256 ^ b) ++ beBytes b n := by
  simp only [beBytes]
  rw [Nat.add_comm a b, List.range_add, List.reverse_append, List.map_append, List.map_reverse,
    List.map_map]
  simp [Function.comp_def, Nat.pow_add, Nat.div_div_eq_div_mul]

/-- The value of a little-endian byte list that is a concatenation. -/
theorem fromBytes'_append (xs ys : List UInt8) :
    fromBytes' (xs ++ ys) = fromBytes' xs + 2 ^ (8 * xs.length) * fromBytes' ys := by
  induction xs with
  | nil => simp [fromBytes']
  | cons x xs ih =>
    simp only [List.cons_append, fromBytes', ih, List.length_cons]
    ring

/-- A little-endian byte list is below `2 ^ (8 * length)`. -/
theorem fromBytes'_lt (xs : List UInt8) : fromBytes' xs < 2 ^ (8 * xs.length) := by
  induction xs with
  | nil => simp [fromBytes']
  | cons x xs ih =>
    simp only [fromBytes', List.length_cons]
    have hx : x.toFin.val < 2 ^ 8 := x.toFin.isLt
    rw [Nat.mul_add, Nat.pow_add, Nat.mul_one]
    calc x.toFin.val + 2 ^ 8 * fromBytes' xs
        < 2 ^ 8 + 2 ^ 8 * fromBytes' xs := by omega
      _ = 2 ^ 8 * (fromBytes' xs + 1) := by ring
      _ ≤ 2 ^ 8 * 2 ^ (8 * xs.length) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (8 * xs.length) * 2 ^ 8 := Nat.mul_comm _ _

/-- Little-endian byte lists of the same length and the same value are equal. -/
theorem fromBytes'_inj : ∀ (xs ys : List UInt8), xs.length = ys.length →
    fromBytes' xs = fromBytes' ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    simp only [fromBytes'] at h
    have hx : x.toFin.val < 2 ^ 8 := x.toFin.isLt
    have hy : y.toFin.val < 2 ^ 8 := y.toFin.isLt
    have h1 : x.toFin.val = y.toFin.val := by omega
    have h2 : fromBytes' xs = fromBytes' ys := by omega
    rw [fromBytes'_inj xs ys (by simpa using hl) h2]
    congr 1
    exact UInt8.toFin_inj.mp (Fin.ext h1)

/-- `beBytes len` only depends on `n` modulo `256 ^ len`. -/
theorem beBytes_mod (len n : Nat) : beBytes len (n % 256 ^ len) = beBytes len n := by
  have := fromBytes'_inj (beBytes len (n % 256 ^ len)).reverse (beBytes len n).reverse (by simp)
    (by rw [fromBytes'_reverse_beBytes, fromBytes'_reverse_beBytes, Nat.mod_mod])
  simpa using this

/-- `readBytes` within bounds is a slice of the underlying list. -/
theorem readBytes_mk (l : List UInt8) (s k : Nat) (h : s + k ≤ l.length) (hs : s < 2 ^ 64)
    (hk : k < 2 ^ 64) : (ByteArray.mk l.toArray).readBytes s k = ByteArray.mk ((l.drop s).take k).toArray := by
  simp only [ByteArray.readBytes, hs, hk, decide_true, Bool.and_self, ite_true, ByteArray.copySlice]
  rw [ByteArray.ext_iff]
  simp [ByteArray.data_append, ffi.ByteArray.zeroesNat, ByteArray.size,
    List.take_drop, h, Nat.min_eq_left (by omega : k ≤ l.length - s)]

theorem uInt256OfByteArray_mk (l : List UInt8) :
    uInt256OfByteArray (ByteArray.mk l.toArray) = UInt256.ofNat (fromBytes' l.reverse) := rfl

/-! ## Calldata with no argument or one static argument -/

@[simp] theorem size_calldataOf_nil (sel : Nat) : (calldataOf sel []).size = 4 := by
  simp [calldataOf, ByteArray.size]

@[simp] theorem size_calldataOf_one (sel n : Nat) : (calldataOf sel [n]).size = 36 := by
  simp [calldataOf, ByteArray.size]

theorem readBytes_calldataOf_arg (sel n : Nat) :
    (calldataOf sel [n]).readBytes 4 32 = ByteArray.mk (beBytes 32 n).toArray := by
  unfold calldataOf
  rw [readBytes_mk] <;> simp

theorem readBytes_calldataOf_word0 (sel n : Nat) :
    (calldataOf sel [n]).readBytes 0 32 = ByteArray.mk (beBytes 4 sel ++ beBytes 28 (n / 256 ^ 4)).toArray := by
  unfold calldataOf
  rw [readBytes_mk] <;> simp [show (32 : Nat) = 28 + 4 from rfl, beBytes_add 28 4 n]
  rw [← List.append_assoc, List.take_left' (by simp)]

/-- `calldataload(4)`: the argument, for any `n` (reduced modulo `2 ^ 256`, as `UInt256.ofNat` does). -/
@[simp] theorem calldataload_arg (sel n : Nat) :
    uInt256OfByteArray ((calldataOf sel [n]).readBytes 4 32) = UInt256.ofNat n := by
  rw [readBytes_calldataOf_arg, uInt256OfByteArray_mk, fromBytes'_reverse_beBytes]
  exact Ratsol.UInt256.ofNat_mod n

/-- `calldataload(0)`: the selector followed by the first 28 bytes of the argument. -/
theorem calldataload_word0 (sel n : Nat) :
    uInt256OfByteArray ((calldataOf sel [n]).readBytes 0 32)
      = UInt256.ofNat (sel % 2 ^ 32 * 2 ^ 224 + n / 2 ^ 32 % 2 ^ 224) := by
  rw [readBytes_calldataOf_word0, uInt256OfByteArray_mk, List.reverse_append, fromBytes'_append,
    fromBytes'_reverse_beBytes, fromBytes'_reverse_beBytes, List.length_reverse, length_beBytes]
  congr 1
  simp only [show (256 : Nat) ^ 4 = 2 ^ 32 from rfl, show (256 : Nat) ^ 28 = 2 ^ 224 from rfl]
  omega

/-- `shr(224, calldataload(0))`: the selector, whatever the argument. -/
@[simp] theorem selector_calldataOf (sel n : Nat) :
    (uInt256OfByteArray ((calldataOf sel [n]).readBytes 0 32)).shiftRight (UInt256.ofNat 224)
      = UInt256.ofNat (sel % 2 ^ 32) := by
  rw [calldataload_word0, Ratsol.UInt256.shiftRight_ofNat]
  simp only [show ¬ (256 ≤ 224 % 2 ^ 256) by decide, ite_false]
  congr 1
  rw [Nat.shiftRight_eq_div_pow, show 224 % 2 ^ 256 = 224 from rfl]
  omega

/-! ## Calldata with two static arguments -/

@[simp] theorem size_calldataOf_two (sel n m : Nat) : (calldataOf sel [n, m]).size = 68 := by
  simp [calldataOf, ByteArray.size]

/-- `calldataload(4)` with two arguments: the first. -/
@[simp] theorem calldataload_arg0_two (sel n m : Nat) :
    uInt256OfByteArray ((calldataOf sel [n, m]).readBytes 4 32) = UInt256.ofNat n := by
  have : (calldataOf sel [n, m]).readBytes 4 32 = ByteArray.mk (beBytes 32 n).toArray := by
    unfold calldataOf
    rw [readBytes_mk] <;> simp
  rw [this, uInt256OfByteArray_mk, fromBytes'_reverse_beBytes]
  exact Ratsol.UInt256.ofNat_mod n

/-- `calldataload(36)` with two arguments: the second. -/
@[simp] theorem calldataload_arg1_two (sel n m : Nat) :
    uInt256OfByteArray ((calldataOf sel [n, m]).readBytes 36 32) = UInt256.ofNat m := by
  have : (calldataOf sel [n, m]).readBytes 36 32 = ByteArray.mk (beBytes 32 m).toArray := by
    unfold calldataOf
    rw [readBytes_mk] <;> simp
    rw [show 36 = (beBytes 4 sel ++ beBytes 32 n).length by simp, ← List.append_assoc, List.drop_left,
      List.take_of_length_le (by simp)]
  rw [this, uInt256OfByteArray_mk, fromBytes'_reverse_beBytes]
  exact Ratsol.UInt256.ofNat_mod m

/-! ## Calldata with three or more static arguments -/

@[simp] theorem size_calldataOf_more (sel a b c : Nat) (args : List Nat) :
    (calldataOf sel (a :: b :: c :: args)).size = 100 + 32 * args.length := by
  have h : ∀ l : List Nat, (l.map (beBytes 32)).flatten.length = 32 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons n l ih => simp only [List.map_cons, List.flatten_cons, List.length_append,
        length_beBytes, ih, List.length_cons]; omega
  simp only [calldataOf, ByteArray.size, List.size_toArray, List.length_append, length_beBytes, h,
    List.length_cons]
  omega

/-- The `i`-th argument, or 0. Not `List.getD`, which `yul_exec` and `simp` rewrite into each other
    with `getElem?`, without end. -/
def argAt : List Nat → Nat → Nat
  | [], _ => 0
  | n :: _, 0 => n
  | _ :: args, i + 1 => argAt args i

@[simp] theorem argAt_zero (n : Nat) (args : List Nat) : argAt (n :: args) 0 = n := rfl
@[simp] theorem argAt_succ (n : Nat) (args : List Nat) (i : Nat) :
    argAt (n :: args) (i + 1) = argAt args i := rfl

/-- The `i`-th word of the encoded arguments. -/
theorem take_drop_flatten_beBytes (args : List Nat) (i : Nat) (hi : i < args.length) :
    (((args.map (beBytes 32)).flatten).drop (32 * i)).take 32 = beBytes 32 (argAt args i) := by
  induction args generalizing i with
  | nil => simp at hi
  | cons n args ih =>
    rw [List.map_cons, List.flatten_cons]
    cases i with
    | zero => rw [Nat.mul_zero, List.drop_zero, List.take_left' (by simp), argAt_zero]
    | succ i =>
      rw [show 32 * (i + 1) = (beBytes 32 n).length + 32 * i by rw [length_beBytes]; omega,
        List.drop_length_add_append, argAt_succ]
      exact ih i (by simpa using hi)

/-- `calldataload(k)` with three or more arguments: the one encoded at `k`. -/
@[simp] theorem calldataload_arg_more (sel a b c : Nat) (args : List Nat) (k : Nat)
    (hk : k = 4 + 32 * ((k - 4) / 32)) (hi : (k - 4) / 32 < (a :: b :: c :: args).length)
    (hb : k < 2 ^ 64) :
    uInt256OfByteArray ((calldataOf sel (a :: b :: c :: args)).readBytes k 32)
      = UInt256.ofNat (argAt (a :: b :: c :: args) ((k - 4) / 32)) := by
  have hsize := size_calldataOf_more sel a b c args
  simp only [List.length_cons] at hi
  generalize hl : a :: b :: c :: args = l at *
  have hlen : l.length = args.length + 3 := by rw [← hl]; rfl
  have : (calldataOf sel l).readBytes k 32
      = ByteArray.mk (beBytes 32 (argAt l ((k - 4) / 32))).toArray := by
    simp only [calldataOf, ByteArray.size, List.size_toArray] at hsize
    have hle : k + 32 ≤ (beBytes 4 sel ++ (l.map (beBytes 32)).flatten).length := by omega
    have hdrop : (beBytes 4 sel ++ (l.map (beBytes 32)).flatten).drop k
        = ((l.map (beBytes 32)).flatten).drop (32 * ((k - 4) / 32)) := by
      have h4 : k = (beBytes 4 sel).length + 32 * ((k - 4) / 32) := by rw [length_beBytes]; exact hk
      conv => lhs; rw [h4, List.drop_length_add_append]
    unfold calldataOf
    rw [readBytes_mk _ _ _ hle hb (by decide), hdrop, take_drop_flatten_beBytes l _ (by omega)]
  rw [this, uInt256OfByteArray_mk, fromBytes'_reverse_beBytes]
  exact Ratsol.UInt256.ofNat_mod _

/-! ## Any calldata: the selector -/

/-- `calldataload(0)` reads the calldata padded with zeros. -/
theorem readBytes_zero_32 (cd : ByteArray) :
    (cd.readBytes 0 32).data.toList = (cd.data.toList ++ List.replicate 32 0).take 32 := by
  rcases cd with ⟨⟨l⟩⟩
  rw [List.take_append, List.take_replicate]
  simp [ByteArray.readBytes, ByteArray.copySlice, ffi.ByteArray.zeroesNat, ByteArray.size]
  omega

/-- For 32 bytes, `shr(224, word)` keeps the value of the first 4. -/
theorem fromBytes'_reverse_div (l : List UInt8) (h : l.length = 32) :
    fromBytes' l.reverse / 2 ^ 224 = fromBytes' (l.take 4).reverse := by
  conv => lhs; rw [← List.take_append_drop 4 l]
  rw [List.reverse_append, fromBytes'_append, List.length_reverse, List.length_drop, h]
  have hlt := fromBytes'_lt (l.drop 4).reverse
  rw [List.length_reverse, List.length_drop, h] at hlt
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, Nat.zero_add]

/-- `shr(224, calldataload(0))` is the selector, for any calldata of at least 4 bytes. -/
theorem selector_eq (cd : ByteArray) (h : 4 ≤ cd.size) :
    (uInt256OfByteArray (cd.readBytes 0 32)).shiftRight (UInt256.ofNat 224)
      = UInt256.ofNat (selectorOf cd) := by
  have hw : uInt256OfByteArray (cd.readBytes 0 32)
      = UInt256.ofNat (fromBytes' (cd.readBytes 0 32).data.toList.reverse) := rfl
  have hlen : (cd.readBytes 0 32).data.toList.length = 32 := by
    rw [readBytes_zero_32]; simp
  have hb := fromBytes'_lt (cd.readBytes 0 32).data.toList.reverse
  rw [List.length_reverse, hlen] at hb
  rw [hw, Ratsol.UInt256.shiftRight_ofNat]
  rw [ite_eq_right (by norm_num)]
  congr 1
  rw [show 224 % 2 ^ 256 = 224 from rfl, Nat.mod_eq_of_lt hb, Nat.shiftRight_eq_div_pow,
    fromBytes'_reverse_div _ hlen, readBytes_zero_32, List.take_take, selectorOf,
    List.take_append_of_le_length (by rw [Array.length_toList]; exact h)]
  rfl

/-- A selector fits in 4 bytes. -/
theorem selectorOf_lt (cd : ByteArray) : selectorOf cd < 2 ^ 32 := by
  have h := fromBytes'_lt (cd.data.toList.take 4).reverse
  rw [List.length_reverse, List.length_take] at h
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))

/-- `and(calldataload(0), shl(224, 0xffffffff))`, as `solc` reads `msg.sig`: the selector in the high
    4 bytes, for any calldata of at least 4 bytes. The mask and the power of two are written as
    literals, the form `simp` leaves them in. -/
theorem selector_mask_eq (cd : ByteArray) (h : 4 ≤ cd.size) :
    (uInt256OfByteArray (cd.readBytes 0 32)).land
        (.ofNat 115792089210356248756420345214020892766250353992003419616917011526809519390720)
      = .ofNat (selectorOf cd
          * 26959946667150639794667015087019630673637144422540572481103610249216) := by
  have hs := congrArg UInt256.toNat (selector_eq cd h)
  generalize uInt256OfByteArray (cd.readBytes 0 32) = w at hs ⊢
  obtain ⟨x, hx, rfl⟩ := Ratsol.UInt256.exists_ofNat w
  have hlt := selectorOf_lt cd
  rw [Ratsol.UInt256.shiftRight_ofNat, ite_eq_right (by norm_num), Ratsol.UInt256.toNat_ofNat,
    Ratsol.UInt256.toNat_ofNat, show 224 % 2 ^ 256 = 224 from rfl, Nat.mod_eq_of_lt hx,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx),
    Nat.mod_eq_of_lt (by omega)] at hs
  rw [Ratsol.UInt256.land_ofNat, Nat.mod_eq_of_lt hx, ← hs]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show 115792089210356248756420345214020892766250353992003419616917011526809519390720 % 2 ^ 256
      = (2 ^ 32 - 1) <<< 224 from rfl,
    show 26959946667150639794667015087019630673637144422540572481103610249216 = 2 ^ 224 from rfl,
    ← Nat.shiftLeft_eq, ← Nat.shiftRight_eq_div_pow, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases h1 : 224 ≤ i
  · by_cases h2 : i < 256
    · simp [h1, show i - 224 < 32 by omega, show 224 + (i - 224) = i by omega]
    · have : x.testBit i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h1, this, show 224 + (i - 224) = i by omega]
  · simp [h1]

/-- `selectorOf` agrees with the encoding. -/
theorem selectorOf_calldataOf (sel : Nat) (args : List Nat) :
    selectorOf (calldataOf sel args) = sel % 2 ^ 32 := by
  simp only [selectorOf, calldataOf]
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
    fromBytes'_reverse_beBytes]
  rfl

/-- `shr(224, calldataload(0))` is the selector of `calldataOf sel args`, for any arguments. -/
@[simp] theorem selector_calldataOf_any (sel : Nat) (args : List Nat) :
    (uInt256OfByteArray ((calldataOf sel args).readBytes 0 32)).shiftRight (UInt256.ofNat 224)
      = UInt256.ofNat (sel % 2 ^ 32) := by
  rw [selector_eq _ (by simp [calldataOf, ByteArray.size]), selectorOf_calldataOf]

/-- `selector_mask_eq` for `calldataOf sel args`, for any arguments. -/
@[simp] theorem selector_mask_calldataOf (sel : Nat) (args : List Nat) :
    (uInt256OfByteArray ((calldataOf sel args).readBytes 0 32)).land
        (.ofNat 115792089210356248756420345214020892766250353992003419616917011526809519390720)
      = .ofNat (sel % 2 ^ 32
          * 26959946667150639794667015087019630673637144422540572481103610249216) := by
  rw [selector_mask_eq _ (by simp [calldataOf, ByteArray.size]), selectorOf_calldataOf]

end Ratsol.Abi
