import Ratsol.Abi.PanicLibrary
import Ratsol.Math.MulDiv
import Ratsol.Yul.Checked

/-!
# OpenZeppelin's `Math.mulDiv`, as `solc` compiles it

`fun_mulDiv(x, y, d)` in `solc` 0.8.39's optimized Yul is `Math.mulDiv(x, y, d)` of OpenZeppelin
Contracts 5.7. Two forms of it are written down here, which differ in how the product is divided when
it fits in one word: with the check for a zero divisor written out (`divideInline`), or, when the contract
has other divisions, by a call of `wrapping_div_uint256` (`divideByCall`).
-/

namespace Ratsol.Yul.MulDiv

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Abi Ratsol.Math Ratsol

/-! ## The code -/

/-- The start of the body: the 512-bit product, as `var_high` and `var_low`. -/
def product : List Stmt := [
  <s var_result := 0>,
  <s let usr$mm := mulmod(var_x, var_y, not(0))>,
  <s let var_low := mul(var_x, var_y)>,
  <s let _1 := lt(usr$mm, var_low)>,
  <s let _2 := sub(usr$mm, var_low)>,
  <s let var_high := sub(_2, _1)>]

/-- The division of a product that fits in one word, with the check for a zero divisor inlined. -/
def divideInline : List Stmt := [
  <s if iszero(var_denominator) {
       mstore(0, shl(224, 0x4e487b71))
       mstore(4, 0x12)
       revert(0, 0x24)
     }>,
  <s var_result := div(var_low, var_denominator)>,
  <s leave>]

/-- The division of a product that fits in one word, by `solc`'s helper function. -/
def divideByCall : List Stmt := [
  <s var_result := wrapping_div_uint256(var_low, var_denominator)>,
  <s leave>]

/-- The rest of the body: the check that the quotient fits, then the 512-bit division. -/
def divideWide : List Stmt := [
  <s if iszero(gt(var_denominator, var_high)) {
       mstore(0, 0x4e487b71)
       mstore(0x20, xor(0x11, mul(3, iszero(var_denominator))))
       revert(0x1c, 0x24)
     }>,
  <s let var_remainder := mulmod(var_x, var_y, var_denominator)>,
  <s let expr := and(var_denominator, sub(0, var_denominator))>,
  <s let var_denominator_1 := div(var_denominator, expr)>,
  <s let expr_1 := xor(mul(0x03, var_denominator_1), 0x02)>,
  <s let expr_2 := mul(expr_1, sub(0x02, mul(var_denominator_1, expr_1)))>,
  <s let expr_3 := mul(expr_2, sub(0x02, mul(var_denominator_1, expr_2)))>,
  <s let expr_4 := mul(expr_3, sub(0x02, mul(var_denominator_1, expr_3)))>,
  <s let expr_5 := mul(expr_4, sub(0x02, mul(var_denominator_1, expr_4)))>,
  <s let expr_6 := mul(expr_5, sub(0x02, mul(var_denominator_1, expr_5)))>,
  <s var_result := mul(
       or(div(sub(var_low, var_remainder), expr),
          mul(sub(var_high, gt(var_remainder, var_low)), add(div(sub(0, expr), expr), 1))),
       mul(expr_6, sub(0x02, mul(var_denominator_1, expr_6))))>]

/-- `fun_mulDiv`, with `divide` for the division of a product that fits in one word. -/
def mulDivDef (divide : List Stmt) : FunctionDefinition :=
  .Def ["var_x", "var_y", "var_denominator"] ["var_result"]
    (product ++ .If <<eq(_2, _1)>> divide :: divideWide)

/-- `solc`'s helper for a division in an `unchecked` block, which still checks the divisor. -/
def wrappingDivDef : FunctionDefinition := <f
  function wrapping_div_uint256(x, y) -> r
  {
    if iszero(y)
    {
      mstore(0, shl(224, 0x4e487b71))
      mstore(4, 0x12)
      revert(0, 0x24)
    }
    r := div(x, y)
  }>

/-! ## The result as a word expression -/

/-- `mulmod(x, y, not(0))`. -/
def residueWord (x y : UInt256) : UInt256 := x.mulMod y (.ofNat (2 ^ 256 - 1))

/-- `_2`: the residues' difference, before the borrow. -/
def differenceWord (x y : UInt256) : UInt256 := (residueWord x y).sub (x.mul y)

/-- `_1`: whether that difference borrows. -/
def borrowWord (x y : UInt256) : UInt256 := (residueWord x y).lt (x.mul y)

/-- `var_high`. -/
def highWord (x y : UInt256) : UInt256 := (differenceWord x y).sub (borrowWord x y)

/-- `expr`: the largest power of two that divides `d`. -/
def twosWord (d : UInt256) : UInt256 := d.land ((UInt256.ofNat 0).sub d)

/-- `var_denominator_1`: the odd part of `d`. -/
def oddWord (d : UInt256) : UInt256 := d.div (twosWord d)

/-- `i * (2 - o * i)`. -/
def stepWord (o i : UInt256) : UInt256 := i.mul ((UInt256.ofNat 2).sub (o.mul i))

/-- The inverse of the odd part: the seed, then six steps. -/
def inverseWord (o : UInt256) : UInt256 :=
  stepWord o (stepWord o (stepWord o (stepWord o (stepWord o (stepWord o
    (((UInt256.ofNat 3).mul o).xor (.ofNat 2)))))))

/-- The product minus the remainder, divided by the power of two, modulo `2 ^ 256`. -/
def shiftedWord (x y d : UInt256) : UInt256 :=
  (((x.mul y).sub (x.mulMod y d)).div (twosWord d)).lor
    (((highWord x y).sub ((x.mulMod y d).gt (x.mul y))).mul
      ((((UInt256.ofNat 0).sub (twosWord d)).div (twosWord d)).add (.ofNat 1)))

/-- `var_result` at the end of the body. -/
def quotientWord (x y d : UInt256) : UInt256 := (shiftedWord x y d).mul (inverseWord (oddWord d))

end Ratsol.Yul.MulDiv
