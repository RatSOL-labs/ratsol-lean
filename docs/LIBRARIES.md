# Library functions: `mulDiv`, `sqrt` and `log2`

How contracts that use these functions of OpenZeppelin's `Math` are proved, and what a specification can say about them.

## `mulDiv`: a 512-bit product divided by a word

OpenZeppelin's `Math.mulDiv(x, y, d)` computes `⌊x * y / d⌋` although `x * y` can need 512 bits. `call_mulDiv` (`Ratsol/Yul/MulDiv.lean`) proves what the Yul function `solc` compiles it to does, for all words `x`, `y` and `d` from any storage, memory and variables, with fuel at least 50 (a specification's call runs with 100):

- `d = 0`: it reverts with `Panic(0x12)`;
- `⌊x * y / d⌋` does not fit in 256 bits: it reverts with `Panic(0x11)`;
- otherwise it returns `⌊x * y / d⌋` and changes nothing.

Symbolic execution on arbitrary words gives the result as a word expression, and `Ratsol/Math/MulDiv.lean` proves on natural numbers that its value is the quotient: the high word of the product from its residues modulo `2 ^ 256` and `2 ^ 256 - 1`, the power of two in `d` as `d & -d`, and the inverse of the odd part by six Newton steps.

The theorem is about a function definition, not a name. It applies to a contract when the kernel checks that the contract's function table holds that definition, which `test/RatsolTest/MulDiv/Code.lean` does for two contracts compiled by `solc` 0.8.39 with OpenZeppelin Contracts 5.7.0, one for each form the theorem covers: with the check for a zero divisor inlined (`MulDivOnce`), and with a call of `wrapping_div_uint256` (`MulDivTwice`).

`vc_meets` uses the theorem by itself: when a contract's function table holds a covered definition, a call of that function is replaced by its result, and the specification can say `x * y / d`. This covers `mulDiv` with `Rounding.Ceil` too, which calls the same function and adds one when `mulmod` finds a remainder. For example, `MulDivShares` in `test/RatsolTest/MulDiv` is proved against:

```
function deposit(uint256 amount) returns (uint256) {
  reverts_if amount * (shares + 1) / (assets + 1) > type(uint256).max;
  ...
  ensures result == amount * (old(shares) + 1) / (old(assets) + 1);
  ...
}
```

The arithmetic of `vc_meets` treats `x * y / d` as one number: it knows that it is not negative and at most `x * y`, that the order of the factors does not matter, and that a product of sums can be multiplied out. A property that needs more, such as that a deposit followed by a withdrawal gives back no more than was deposited, is not proved by it.

When every caller passes the same constant, `solc` specializes the function for it, once for each combination of constants in the contract. These forms are covered too: a constant factor, as in `mulDiv(paid, 1e18, bought)`, a constant divisor, as in a fee of `mulDiv(amount, rate, 10_000)`, and both. For a constant divisor `d = 2 ^ k * o` with `o` odd, the shifts by `k` and the inverse of `o` are constants in the code. `Ratsol/Yul/MulDivConstant.lean` proves for any constants that pass a check (`Divisor.valid`: that `o` times the inverse is 1 modulo `2 ^ 256`, for example) that the call returns the quotient or reverts with `Panic(0x11)`; the kernel computes the check for each contract. `MulDivRates` in `test/RatsolTest/MulDiv` has five such functions.

Limits: a constant 1 or `type(uint256).max`, as the divisor or a factor, gives another body, which is not covered: such a contract is `UNKNOWN`. `solc` 0.8.26 to 0.8.39 write the same definition. The releases before 0.8.26 keep the constant 2 in a variable, which is another definition and is not covered. Other settings of `solc` and other versions of OpenZeppelin can also give another one. The kernel check then fails, and the theorem does not apply.

## `sqrt`: a square root by Newton's method

OpenZeppelin's `Math.sqrt(a)` computes `⌊√a⌋` without a loop: seven comparisons find the power of two below the root, and six steps `(x + a / x) / 2` refine it. `call_sqrt` (`Ratsol/Yul/Sqrt.lean`) proves that a call of the Yul function `solc` compiles it to returns `⌊√a⌋` for every word `a` and changes nothing, with fuel at least 50. `Ratsol/Math/Sqrt.lean` proves why six steps are enough: the distance to the root after them is bounded by a number that depends only on the first power of two, and the kernel computes that number for each of the 128 there are.

As for `mulDiv`, the theorem is about the function's definition, which the kernel checks in each contract's function table, and `vc_meets` uses it by itself. The specification language has no root. A specification says which squares the result lies between:

```
function root(uint256 a) returns (uint256) {
  reverts_if msg.value != 0;
  ensures result * result <= a;
  ensures a < (result + 1) * (result + 1);
}
```

As for `mulDiv`, the definition is the one `solc` 0.8.26 to 0.8.39 write; earlier releases give another one, which is not covered.

This also covers `Rounding.Ceil`, and roots of a checked product such as `Math.sqrt(x * y)`, the first liquidity of a constant product pool (`SqrtPool`). A condition that needs the root itself, such as `supply + √(x * y)` not fitting in a word, cannot be written in a `reverts_if`.

## `log2`: a logarithm by binary search

OpenZeppelin's `Math.log2(a)` finds `⌊log₂ a⌋` bit by bit, with six comparisons and a table for the last two bits, and has no branch. The logarithm of 0 is 0. `solc` writes it into the caller when it is used once and keeps the function `fun_log2` otherwise, so there is no function definition to rely on, as there is for `sqrt`. None is needed: `Ratsol/VC/Log2.lean` has one rewrite for each word on the way, which holds whatever code computes that word, and `vc_meets` arrives at the logarithm in both forms.

The specification language has no logarithm. A specification says which powers of two the argument lies between, and what happens at 0:

```
function log(uint256 a) returns (uint256) {
  reverts_if msg.value != 0;
  ensures a == 0 ==> result == 0;
  ensures a > 0 ==> 2 ** result <= a;
  ensures a < 2 ** (result + 1);
}
```

This also covers `Rounding.Ceil`. `Math.log10` and `Math.log256` are not covered.

What the arithmetic of `vc_meets` knows of a power `b ** x` with a variable exponent is little: that it is positive for a positive `b`, that `2 ** x` fits in a word exactly when `x` is below 256, and, for a number `b`, how `b ** (x + 1)` and `b ** (x - 1)` relate to `b ** x`. The search for a counterexample gives the solver powers of a power of two only; one that depends on another power, such as `10 ** decimals`, may not be found.
