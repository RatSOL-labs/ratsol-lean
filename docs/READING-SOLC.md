# Reading `solc`'s output

How the Yul becomes the code the proofs run on, and how storage slots and selectors are checked against `solc`.

## Reading `solc`'s Yul

The proofs run on the Yul that `solc` actually produced. `Ratsol.Yul.readRuntime` takes `solc`'s `irOptimized` output as text, comments and object notation included, and returns the runtime contract as EVMYulLean's AST, in four steps:

1. **Lex and parse** (`Lexer.lean`, `Parser.lean`) into a syntax tree (`Cst.lean`) that keeps every distinction the text makes: a declaration and an assignment differ, literals keep their spelling, function definitions stay where they are written.
2. **Round trip** (`Print.lean`, `RoundTrip.lean`): the tree is printed again and must equal the text after removing comments and whitespace (one space is kept between two words; string literals stay byte for byte). A parser that dropped, added, reordered or regrouped code fails here.
3. **Pick the object**: for the runtime contract, the single object nested in the outer one (`C_deployed`); for the creation code (`readCreation`), the outer object's own code.
4. **Lower** (`Lower.lean`) to EVMYulLean's AST: function definitions move to the contract's function table, builtins are resolved with the table of EVMYulLean's own Yul notation, `memoryguard(n)` becomes `n` (it returns its argument), and literals become words (string literals left-aligned, at most 32 bytes). The name in `datasize` and `dataoffset` may be longer, but must be the name of the object itself or of one nested in it (see [DEPLOYMENT.md](DEPLOYMENT.md)).

Any input outside what is supported is an error, never a partial result; lexing and parsing errors give a line and column. Not supported: types on identifiers, non-ASCII bytes outside comments, `for` loops with a non-empty initializer (`solc`'s optimizer moves initializers out of loops), and builtins that EVMYulLean's notation does not name (`create`, `create2`, `linkersymbol`, `verbatim`, `pc`, `difficulty`, `clz`), and `extcodecopy` and `extcodehash`, which the notation names but the Yul semantics does not run (before the fork's `ratsol-v0.6` such a builtin returned an empty state instead of an error). The builtins that read the bytes of the code being run (`codesize`, `codecopy`, `datasize`, `dataoffset`, `datacopy`) are accepted only in creation code: the semantics takes those bytes from the execution environment, which a deployment fills in (`Ratsol/Yul/Deploy.lean`) and a call does not. `setimmutable` is accepted only in creation code, once for each name, and `loadimmutable` only in runtime code (see [DEPLOYMENT.md](DEPLOYMENT.md)). Calls of functions defined nowhere in the code, functions defined twice and duplicate `switch` cases are rejected too. Not checked, as `solc`'s output always gets them right: the number of arguments and return values of calls, and Yul's scoping (a call is accepted if the function is defined anywhere in the code, a variable is not checked to be declared). A builtin the notation names may still be unimplemented in the semantics (`extcodesize`, for example, is an error when run).

**What is checked, and by whom.** Everything above is written with structural recursion, so the Lean kernel can run it. The examples use this:

```lean
def ownerYul : String := include_str "Owner.yul"            -- snapshot of solc's output
def ownerCode : YulContract := yul_runtime% ownerYul        -- the parser, run while elaborating
theorem ownerCode_read : readRuntime ownerYul = .ok ownerCode := by kernel_rfl
```

The theorem is checked by the kernel evaluating the parser on the snapshot, so neither the `yul_runtime%` elaborator nor compiled code is trusted for it. Kernel time grows faster than the text: 1–2 s for each example (2–4 KB), 5 s for a 10 KB `irOptimized` output, and 66 s for a 35 KB unoptimized output with 110 functions. What stays trusted is the parser and the lowering themselves, as definitions. They are cross-checked in two ways: the round trip above covers the parser, and the lowering is compared with EVMYulLean's notation, an independent translation from text to AST, on the six example contracts (their old hand-pasted code, removed now, was equal to the parser's result) and on all 55 differential test programs, which cover loops, `break`, `continue`, `leave` and functions with several return values (`test/RatsolTest/Parser/DiffPrograms.lean`).

Snapshots (`test/RatsolTest/*/*.yul`) are compared with `solc`'s current output by `scripts/check_yul.py` (those in `MulDiv/`, `Sqrt/` and `Log2/` by `scripts/check_openzeppelin_yul.py`, and in `SignedOps/`, `Events/`, `Emits/`, `Allowance/` and `ZeroAddress/` by `scripts/check_test_yul.py`), which are not part of `lake build`. Lake does not see files read with `include_str`, so `lakefile.lean` declares the snapshots as an input of the test library: changing one rebuilds the tests.

## Storage layout and selectors, checked against `solc`

A theorem about a contract names storage slots and function selectors as numbers. If a number is
wrong, the theorem still holds, but about the wrong thing: a property of a slot nobody writes, or of
calldata that calls another function. Three layers keep these numbers honest.

1. **The rule in Lean.** `Ratsol.Layout.layout` places the state variables of the supported subset
   as Solidity does: in declaration order, packing value types into a slot while they fit, and a
   slot of its own for each mapping (`m[k]` itself lives at `mappingSlot p k`). A struct starts a new slot,
   has its members placed by the same rule, and ends its last slot; in a mapping, its members are placed
   from the slot of the entry on (`memberSlot p k i`). The result is proved
   to keep variables apart: no two share a byte, and none shares a mapping's slot. Each example's
   `Interface.lean` lists its state variables, and a theorem checked by the kernel states the slots
   and offsets `layout` gives them. Range's proofs use the fields themselves, proved equal to that
   layout (`fields_layout`); the other examples' proofs write their slots as numerals, the same
   numbers that theorem states, and the getter theorems (layer 3) tie them to the contract.
   `Ratsol.Abi.signature` and `getterParams` build the canonical signatures of functions and getters.
2. **The cross-check.** `scripts/check_solc_json.py` keeps a snapshot of `solc`'s standard JSON output
   next to each Yul snapshot, with the AST, `storageLayout` and `methodIdentifiers`, and checks that
   the same compilation produces the Yul snapshot the proofs run on.
   `lake exe crossCheck` reads each snapshot and compares, line by line: the layout Lean computes
   from the declarations in the AST with `storageLayout` (name, type, slot, offset, size), and the
   members of each struct with those `solc` gives for its type; the
   selector Lean computes for each external or public function and getter with `methodIdentifiers`,
   and both lists of functions with each other; the topic Lean computes for each event with the
   AST's `eventSelector`; and the example's hand-written variables, selector constants and events
   with the same output. Selectors and topics are hashed with the native keccak256 the
   semantics uses, which the kernel cannot run, so this layer is a check by two independent
   implementations, not a proof.
3. **Getters.** For each public variable, a theorem runs its getter on the whole dispatcher with
   symbolic storage and states that it returns the value at the slot (or field) the proofs use. A
   wrong layout would make that theorem fail. These statements are written by hand today, and
   proved by `vc_prove`, for every example except Receiver, whose getters only run in its concrete
   scenarios.

The contract is read with what it inherits: the state variables and functions of its bases, in the order of the AST's `linearizedBaseContracts`.

Reading `solc`'s output is strict: a storage base slot set with `layout at`, a
`transient` variable, or a type outside the subset is an error, so no variable or
function is left out of the comparison. A `constant` may have any type: it takes no storage, since
`solc` writes its value where it is used, and only the getter of a `public` one is compared.
An `immutable` takes no storage either: its declaration is kept apart, with the number the Yul names it by.
