import Ratsol.VC.Memory
import Ratsol.Yul.ConstructorArgs

/-!
# Constructor arguments during symbolic execution

`argFacts` gives `vc_loop` what it needs to run a constructor with the arguments `args`, as equations
to rewrite with, whatever the size of the bytecode and the number of arguments:

- the size of the code's bytes, the creation bytecode followed by the arguments;
- memory after `codecopy` of the arguments: three words, zeros, then the arguments
  (`Ratsol.Yul.write_abiWords`);
- `mload` of each argument from that memory (`lookupAt_abiWords`);
- the word of each argument in the copy and in the code's bytes (`wordAt_abiWords`, `wordAt_args`): a
  constructor with a struct parameter writes to memory between the copy and the reads, and a read past
  such writes is one of these.

The first three words are used as before the copy, by the lemmas of `vc_simp` on memory that starts
with three words (`Ratsol.Yul.Words`).
-/

namespace Ratsol.VC

open Lean Meta EvmYul Ratsol.Yul

/-- `mload(q)` of argument `i`, whose value is `x`, when memory holds three words, `z` zeros, then
    the arguments. -/
theorem lookupAt_abiWords (args : List Nat) (i x : Nat) (hx : args[i]? = some x)
    (a b c aw : UInt256) (z q : Nat) (hq : q = 96 + z + 32 * i) (hw : q / 32 + 1 ≤ aw.toNat)
    (hw' : aw.toNat ≤ 2 ^ 250) :
    lookupAt (a.toByteArray ++ b.toByteArray ++ c.toByteArray
      ++ (ffi.ByteArray.zeroesNat z ++ abiWords args)) aw (.ofNat q) = .ofNat x := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  have hsize := size_three_words a b c
  rw [lookupAt_eq _ hw hw', readWithPadding_append_ge _ _ _ _ (by omega),
    readWithPadding_append_ge _ _ _ _ (by rw [size_zeroesNat]; omega), hsize, size_zeroesNat,
    show q - 96 - z = 32 * i by omega, readWithPadding_abiWords _ _ hi,
    fromByteArrayBigEndian_toByteArray]
  rw [ByteArray.size_append, hsize, ByteArray.size_append, size_zeroesNat, size_abiWords]
  omega

/-- `size_append_abiWords` with the sizes as numbers. -/
theorem size_code {creation : ByteArray} {args : List Nat} {size total : Nat}
    (hsize : creation.size = size) (htotal : size + 32 * args.length = total) :
    (creation ++ abiWords args).size = total := by
  rw [size_append_abiWords, hsize, htotal]

/-- `write_abiWords` with the sizes as numbers. -/
theorem write_args {creation : ByteArray} {args : List Nat} {size argSize : Nat}
    (hsize : creation.size = size) (hargSize : 32 * args.length = argSize) (hpos : 0 < argSize)
    (a b c : UInt256) (p : Nat) (hp : 96 ≤ p) :
    (creation ++ abiWords args).write size (a.toByteArray ++ b.toByteArray ++ c.toByteArray) p
        argSize
      = a.toByteArray ++ b.toByteArray ++ c.toByteArray
        ++ (ffi.ByteArray.zeroesNat (p - 96) ++ abiWords args) := by
  subst hsize hargSize
  exact write_abiWords _ _ (List.length_pos_iff.1 (by omega)) a b c p hp

/-- The word of argument `i`, whose value is `x`, in the code's bytes. -/
theorem wordAt_args {creation : ByteArray} {size : Nat} (hsize : creation.size = size)
    (args : List Nat) (i x q : Nat) (hx : args[i]? = some x) (hq : size + 32 * i = q) :
    wordAt (creation ++ abiWords args) q = .ofNat x := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  subst hsize hq
  rw [wordAt_append_ge _ _ _ (Nat.le_add_right ..), Nat.add_sub_cancel_left, wordAt,
    readWithPadding_abiWords _ _ hi, fromByteArrayBigEndian_toByteArray]

/-- The word of argument `i`, whose value is `x`, past `z` zeros. -/
theorem wordAt_abiWords (args : List Nat) (i x : Nat) (hx : args[i]? = some x) (z q : Nat)
    (hq : q = z + 32 * i) :
    wordAt (ffi.ByteArray.zeroesNat z ++ abiWords args) q = .ofNat x :=
  wordAt_args (size_zeroesNat z) args i x q hx hq.symm

/-- The facts about the code's bytes `creation ++ abiWords args`, for the list `args` of the
    arguments `xs` and a proof `hsize` that `creation` has `size` bytes. -/
def argFacts (creation args : Expr) (xs : Array Expr) (size : Nat) (hsize : Expr) :
    MetaM (Array Expr) := do
  let argSize := 32 * xs.size
  let hlength ← mkEqRefl (mkNatLit argSize)
  let length ← mkAppM ``List.length #[args]
  let sizeE ← mkAppM ``HMul.hMul #[mkNatLit 32, length]
  let htotal ← mkExpectedTypeHint (← mkEqRefl (mkNatLit (size + argSize)))
    (← mkEq (← mkAppM ``HAdd.hAdd #[mkNatLit size, sizeE]) (mkNatLit (size + argSize)))
  let mut facts := #[← mkAppOptM ``size_code
    #[creation, args, mkNatLit size, mkNatLit (size + argSize), hsize, htotal]]
  if xs.isEmpty then return facts
  facts := facts.push (← mkAppOptM ``write_args #[creation, args, mkNatLit size, mkNatLit argSize,
    hsize, ← mkExpectedTypeHint hlength (← mkEq sizeE (mkNatLit argSize)),
    ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit argSize])])
  for i in [:xs.size] do
    let hx ← mkEqRefl (← mkAppM ``Option.some #[xs[i]!])
    facts := facts.push (← mkAppM ``lookupAt_abiWords #[args, mkNatLit i, xs[i]!, hx])
    facts := facts.push (← mkAppM ``wordAt_abiWords #[args, mkNatLit i, xs[i]!, hx])
    let position := mkNatLit (size + 32 * i)
    let hq ← mkExpectedTypeHint (← mkEqRefl position)
      (← mkEq (← mkAppM ``HAdd.hAdd #[mkNatLit size, mkNatLit (32 * i)]) position)
    facts := facts.push (← mkAppM ``wordAt_args #[hsize, args, mkNatLit i, xs[i]!, position, hx, hq])
  return facts

end Ratsol.VC
