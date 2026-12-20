import RatsolTest.Diff.Case

/-!
# Differential cases: arithmetic, comparison and bit operations

Each case stores a list of results in consecutive slots, with operands at the edges: division and
modulo by zero, the most negative number, wrap-around, shifts by 256 or more, and so on.
`shl(255, 1)` is the most negative signed number and `not(0)` is -1.
-/

namespace RatsolTest.Diff.Arithmetic

open RatsolTest.Diff

def cases : List DiffCase := [
  { name := "division"
    code := <yul {
      sstore(0, div(7, 0))
      sstore(1, div(7, 2))
      sstore(2, sdiv(shl(255, 1), not(0)))
      sstore(3, sdiv(sub(0, 7), 2))
      sstore(4, sdiv(7, 0))
      sstore(5, mod(7, 0))
      sstore(6, mod(7, 3))
      sstore(7, smod(sub(0, 7), 2))
      sstore(8, smod(7, sub(0, 2)))
      sstore(9, smod(7, 0))
    } > },
  { name := "modularAndExp"
    code := <yul {
      sstore(0, add(not(0), 2))
      sstore(1, sub(0, 1))
      sstore(2, mul(shl(255, 1), 2))
      sstore(3, addmod(not(0), 2, 0))
      sstore(4, addmod(not(0), not(0), 7))
      sstore(5, mulmod(not(0), not(0), 12345))
      sstore(6, mulmod(3, 4, 0))
      sstore(7, exp(2, 255))
      sstore(8, exp(3, 300))
      sstore(9, exp(0, 0))
      sstore(10, exp(not(0), 3))
    } > },
  { name := "signextend"
    code := <yul {
      sstore(0, signextend(0, 0xff))
      sstore(1, signextend(0, 0x7f))
      sstore(2, signextend(1, 0x8000))
      sstore(3, signextend(0, 0x1ff))
      sstore(4, signextend(31, shl(255, 1)))
      sstore(5, signextend(40, 0x80))
      sstore(6, signextend(not(0), 0x80))
    } > },
  { name := "comparisons"
    code := <yul {
      sstore(0, lt(1, 2))
      sstore(1, gt(1, 2))
      sstore(2, slt(not(0), 0))
      sstore(3, sgt(not(0), 0))
      sstore(4, slt(shl(255, 1), sub(shl(255, 1), 1)))
      sstore(5, eq(not(0), sub(0, 1)))
      sstore(6, iszero(0))
      sstore(7, iszero(2))
      sstore(8, lt(not(0), 0))
    } > },
  { name := "bitOperations"
    code := <yul {
      let x := 0x0102030405060708091011121314151617181920212223242526272829303132
      sstore(0, byte(0, x))
      sstore(1, byte(31, x))
      sstore(2, byte(32, x))
      sstore(3, byte(not(0), x))
      sstore(4, and(x, 0xff00))
      sstore(5, or(x, 0xff))
      sstore(6, xor(x, x))
      sstore(7, not(x))
    } > },
  { name := "shifts"
    code := <yul {
      let neg := sub(0, 16)
      sstore(0, shl(256, 1))
      sstore(1, shl(255, 3))
      sstore(2, shr(256, not(0)))
      sstore(3, shr(4, 0xff))
      sstore(4, sar(4, neg))
      sstore(5, sar(256, neg))
      sstore(6, sar(256, 16))
      sstore(7, sar(4, 0xff))
      sstore(8, shl(not(0), 1))
      sstore(9, sar(not(0), neg))
    } > }
]

end RatsolTest.Diff.Arithmetic
