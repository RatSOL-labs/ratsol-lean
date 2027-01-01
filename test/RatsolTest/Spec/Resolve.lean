import Ratsol.Tactic.KernelRfl
import Ratsol.Spec.Resolve

/-!
# Checking specifications: names, types and places

The interface below has packed fields (slots 0 and 1), a mapping (slot 2), a full-slot variable
(slot 3) and an unsupported mapping (slot 4). Each example is checked by running the parser and the
checker (`rfl`).
-/

namespace RatsolTest.Spec.Resolve

open Ratsol.Spec Ratsol.Layout

set_option maxRecDepth 20000

def iface : Interface where
  contract := "C"
  vars := [⟨"low", .uint 128⟩, ⟨"high", .uint 128⟩, ⟨"keeper", .address⟩, ⟨"frozen", .bool⟩,
    ⟨"balances", .mapping .address (.uint 256)⟩, ⟨"total", .uint 256⟩,
    ⟨"ids", .mapping (.uint 256) (.uint 256)⟩]
  selectors := [("f()", 1), ("g(uint256,address)", 2), ("h(address)", 3)]
  unselected := []

/-- The `ensures` formula of `g(uint256 x, address a) returns (uint256)` with the clause `e`, in a
specification of every function of the interface. -/
def ensuresOf (e : String) : Except String Formula :=
  (checkText iface ("spec C { function g(uint256 x, address a) returns (uint256) { ensures " ++ e ++
    "; } function f() { } function h(address a) { } }")).map fun c => (c.functions.map (·.ensures)).headD .ff

/-- The error message of checking `text`, or `"ok"`. -/
def err (text : String) : String :=
  match checkText iface text with
  | .ok _ => "ok"
  | .error e => e

/-- The `ensures` formula of `f() returns (uint256 a, bool, int24 b)` with the clause `e`. -/
def ensuresOfSeveral (e : String) : Except String Formula :=
  (checkText { contract := "C", vars := [⟨"total", .uint 256⟩], selectors := [("f()", 1)], unselected := [] }
    ("spec C { function f() returns (uint256 a, bool, int24 b) { ensures " ++ e ++ "; } }")).map
      fun c => (c.functions.map (·.ensures)).headD .ff

-- Several return values are called by their names, of which `result` is none.
example : ensuresOfSeveral "a == old(total) && b < 0" =
    .ok (.and (.eq (.result 0) (.word true 0)) (.lt (.signed 24 (.result 2)) (.lit 0))) := rfl
example : ensuresOfSeveral "result == 0" = .error "line 1, column 60: result needs a function that \
    returns one value: give each a name in returns (...)" := rfl
example : ensuresOfSeveral "forall (uint8 a) a == 0" =
    .error "line 1, column 60: the name 'a' is already used" := rfl

-- Two private variables of the same name, of a contract and of its base contract: the name says neither,
-- and the other variables can still be read.
example : (checkText
    { contract := "C", vars := [⟨"x", .bool⟩, ⟨"y", .uint 256⟩, ⟨"x", .uint 256⟩],
      selectors := [("f()", 1)], unselected := [] }
    "spec C { function f() { ensures x == 0; } }").toOption.isNone = true := rfl
example : (checkText
    { contract := "C", vars := [⟨"x", .bool⟩, ⟨"y", .uint 256⟩, ⟨"x", .uint 256⟩],
      selectors := [("f()", 1)], unselected := [] }
    "spec C { function f() { ensures y == 0; } }").map (·.functions.map (·.ensures)) =
      .ok [.eq (.word false 1) (.lit 0)] := rfl

-- A mapping entry, after and before the call (`old`), and a parameter.
example : ensuresOf "balances[msg.sender] == old(balances[msg.sender]) - x" =
    .ok (.eq (.entry false 2 .sender) (.sub (.entry true 2 .sender) (.param 0))) := rfl

-- Packed fields are read as their bytes of the slot; a `bool` is "not zero".
example : ensuresOf "low <= high && !frozen && keeper == a" =
    .ok (.and (.and (.le (.field false ⟨0, 0, 16⟩) (.field false ⟨0, 16, 16⟩))
      (.not (.isTrue (.field false ⟨1, 20, 1⟩)))) (.eq (.field false ⟨1, 0, 20⟩) (.param 1))) := rfl

-- A variable that fills its slot is the word; `?:`, `result`, `>` as `<` swapped.
example : ensuresOf "total == old(total) + (x < 5 ? x : 5) && result > 0" =
    .ok (.and (.eq (.word false 3) (.add (.word true 3) (.ite (.lt (.param 0) (.lit 5)) (.param 0) (.lit 5))))
      (.lt (.lit 0) (.result 0))) := rfl

-- A quotient and a remainder are numbers.
example : ensuresOf "result == x * total / 3 && x % 2 == 0" =
    .ok (.and (.eq (.result 0) (.div (.mul (.param 0) (.word false 3)) (.lit 3)))
      (.eq (.mod (.param 0) (.lit 2)) (.lit 0))) := rfl

-- So is a power.
example : ensuresOf "2 ** result <= x" =
    .ok (.le (.pow (.lit 2) (.result 0)) (.param 0)) := rfl

-- `address(0)` is the address 0: it can be compared with an address, be one side of `?:` and be a key.
example : ensuresOf "a != address(0) && keeper == (x == 0 ? address(0) : a)" =
    .ok (.and (.not (.eq (.param 1) (.lit 0)))
      (.eq (.field false ⟨1, 0, 20⟩) (.ite (.eq (.param 0) (.lit 0)) (.lit 0) (.param 1)))) := rfl
example : ensuresOf "balances[address(0)] == 0" = .ok (.eq (.entry false 2 (.lit 0)) (.lit 0)) := rfl
-- It is not a number, and 0 is not an address.
example : ensuresOf "x == address(0)" =
    .error "line 1, column 63: '==' cannot take a number and an address" := rfl
example : ensuresOf "a == 0" = .error "line 1, column 63: '==' cannot take an address and a number" := rfl

-- `forall` binds a variable below the type's bound; `bound 0` is the innermost one.
example : ensuresOf "forall (address b) b != a ==> balances[b] == old(balances[b])" =
    .ok (.all (2 ^ 160) (.imp (.not (.eq (.bound 0) (.param 1)))
      (.eq (.entry false 2 (.bound 0)) (.entry true 2 (.bound 0))))) := rfl

-- `type(T).max`, and `==` between propositions is `↔`.
example : ensuresOf "(x <= type(uint8).max) == frozen" =
    .ok (.iff (.le (.param 0) (.lit 255)) (.isTrue (.field false ⟨1, 20, 1⟩))) := rfl

-- Clauses of one kind combine: `requires` and `ensures` with `∧`, `reverts_if` with `∨`; a function
-- gets its selector; a contract with a mapping assumes `MappingSlotsInjective` for its 5 slots.
example : (checkText iface "spec C { function h(address a) { reverts_if msg.value != 0; requires total > 0; reverts_if a == msg.sender; } function f() { } function g(uint256 x, address a) { } }").map
      (fun c => (c.slotsHyp, c.functions.map fun f => (f.entry, f.requires, f.revertsIf, f.ensures))) =
    .ok (some 5, [
      (.selector 3, .lt (.lit 0) (.word false 3), .or (.not (.eq .value (.lit 0))) (.eq (.param 0) .sender), .tt),
      (.selector 1, .tt, .ff, .tt), (.selector 2, .tt, .ff, .tt)]) := rfl

-- Without a mapping there is no hypothesis.
example : (checkText
    { contract := "C", vars := [⟨"owner", .address⟩],
      selectors := [("f()", 1)], unselected := [] } "spec C { function f() { } }").map (·.slotsHyp) =
    .ok none := rfl

-- Errors, at the clause or the function.
example : err "spec C { function g(uint256 x, address a) { ensures y == 1; } }" =
    "line 1, column 45: unknown name 'y'" := rfl
example : err "spec C { function g(uint256 x, address a) { ensures a / x == 1; } }" =
    "line 1, column 45: '/' cannot take an address and a number" := rfl
example : err "spec C { function g(uint256 x, address a) { ensures 2 ** a == 1; } }" =
    "line 1, column 45: '**' cannot take a number and an address" := rfl
example : err "spec C { function g(uint256 x, address a) { requires old(total) == 0; } }" =
    "line 1, column 45: old(...) is only allowed in ensures and update" := rfl
example : err "spec C { function g(uint256 x, address a) { ensures old(old(total)) == 0; } }" =
    "line 1, column 45: old(...) inside old(...)" := rfl
example : err "spec C { function g(uint256 x, address a) { ensures result; } }" =
    "line 1, column 45: result needs a function that returns a value" := rfl
example : err "spec C { function g(uint256 x, address a) { reverts_if result; } }" =
    "line 1, column 45: result is only allowed in ensures and update" := rfl
example : err "spec C { function g(uint256 x, address a) { ensures ids[x] == 0; } }" =
    "line 1, column 45: 'ids': only mappings from address to uint256 are supported" := rfl
example : err "spec C { function g(uint256 x, address a) { ensures balances == 0; } }" =
    "line 1, column 45: the mapping 'balances' needs an index" := rfl
example : err "spec C { function g(uint256 x, address a) { ensures balances[x] == 0; } }" =
    "line 1, column 45: the key of 'balances' must be an address, not a number" := rfl
example : err "spec C { function g(uint256 x, address a) { ensures x[a] == 0; } }" =
    "line 1, column 45: 'x' is not a mapping" := rfl
example : err "spec C { function g(uint256 x, address a) { ensures x + msg.sender == 0; } }" =
    "line 1, column 45: '+' cannot take a number and an address" := rfl
example : err "spec C { function g(uint256 x, address a) { ensures x; } }" =
    "line 1, column 45: a clause must be a proposition, not a number" := rfl
example : err "spec C { function g(uint256 x, address a) { ensures forall (address a) a == a; } }" =
    "line 1, column 45: the name 'a' is already used" := rfl
example : err "spec C { function g(uint256 x, address a) { ensures x == type(address).max; } }" =
    "line 1, column 45: type(address).max needs an integer type" := rfl
example : err "spec C { function g(uint256 x, address a) { ensures (x < 1 ? frozen : true); } }" =
    "line 1, column 45: '?:' needs two numbers, two addresses or two bytesN of the same N, not a proposition and a proposition" :=
  rfl
example : err "spec C { function q() { } }" = "line 1, column 10: the contract has no function q()" := rfl
example : err "spec C { function h(address keeper) { } }" =
    "line 1, column 10: the parameter 'keeper' has the name of a state variable" := rfl
example : err "spec C { function g(uint256 x, address x) { } }" =
    "line 1, column 10: the parameter 'x' is declared twice" := rfl
example : err "spec C { function f() { } function f() { } }" =
    "line 1, column 27: the function f() is specified twice" := rfl

-- `bytesN`: `tag`, `stage` and `code` share slot 0, `hash` fills slot 1. Values of the same `N`
-- compare with `==` and `!=` only, and `forall` ranges over all of them.
def bytesEnsures (e : String) : Except String Formula :=
  (checkText { contract := "C", vars := [⟨"tag", .fixedBytes 4⟩, ⟨"stage", .uint 24⟩, ⟨"code", .fixedBytes 20⟩,
      ⟨"hash", .fixedBytes 32⟩], selectors := [("f(bytes4,bytes32)", 1)], unselected := [] }
    ("spec C { function f(bytes4 t, bytes32 h) returns (bytes20) { ensures " ++ e ++ "; } }")).map
      fun c => (c.functions.map (·.ensures)).headD .ff

example : bytesEnsures "tag == t && hash != h && result == old(code)" =
    .ok (.and (.and (.eq (.field false ⟨0, 0, 4⟩) (.param 0)) (.not (.eq (.word false 1) (.param 1))))
      (.eq (.result 0) (.field true ⟨0, 7, 20⟩))) := rfl
example : bytesEnsures "tag == (stage == 0 ? t : old(tag))" =
    .ok (.eq (.field false ⟨0, 0, 4⟩) (.ite (.eq (.field false ⟨0, 4, 3⟩) (.lit 0)) (.param 0)
      (.field true ⟨0, 0, 4⟩))) := rfl
example : bytesEnsures "forall (bytes2 b) b == b" =
    .ok (.all (2 ^ 16) (.eq (.bound 0) (.bound 0))) := rfl
example : bytesEnsures "t == h" =
    .error "line 1, column 62: '==' cannot take a bytes4 and a bytes32" := rfl
example : bytesEnsures "t != 0" =
    .error "line 1, column 62: '!=' cannot take a bytes4 and a number" := rfl
example : bytesEnsures "tag < t" =
    .error "line 1, column 62: '<' cannot take a bytes4 and a bytes4" := rfl
example : bytesEnsures "result == (stage == 0 ? t : h)" =
    .error "line 1, column 62: '?:' needs two numbers, two addresses or two bytesN of the same N, not a bytes4 and a bytes32" := rfl
example : bytesEnsures "type(bytes4).max == 0" =
    .error "line 1, column 62: type(bytes4).max needs an integer type" := rfl

-- `intN`: `lower` and `upper` share slot 0 with `stage`, `pnl` fills slot 1. A signed value is the
-- integer its bits stand for, and it is a number like the unsigned ones.
def signedEnsures (e : String) : Except String Formula :=
  (checkText { contract := "C", vars := [⟨"lower", .int 24⟩, ⟨"upper", .int 24⟩, ⟨"stage", .uint 24⟩, ⟨"pnl", .int 256⟩,
      ⟨"deltas", .mapping .address (.int 256)⟩], selectors := [("f(int24,int256)", 1)], unselected := [] }
    ("spec C { function f(int24 t, int256 d) returns (int24) { ensures " ++ e ++ "; } }")).map
      fun c => (c.functions.map (·.ensures)).headD .ff

example : signedEnsures "pnl == old(pnl) + d && result <= upper" =
    .ok (.and (.eq (.signed 256 (.word false 1)) (.add (.signed 256 (.word true 1)) (.signed 256 (.param 1))))
      (.le (.signed 24 (.result 0)) (.signed 24 (.field false ⟨0, 3, 3⟩)))) := rfl
example : signedEnsures "t + stage >= -5" =
    .ok (.le (.sub (.lit 0) (.lit 5)) (.add (.signed 24 (.param 0)) (.field false ⟨0, 6, 3⟩))) := rfl
example : signedEnsures "type(int24).min <= t && t <= type(int24).max" =
    .ok (.and (.le (.sub (.lit 0) (.lit (2 ^ 23))) (.signed 24 (.param 0)))
      (.le (.signed 24 (.param 0)) (.lit (2 ^ 23 - 1)))) := rfl
example : signedEnsures "type(uint8).min == 0" = .ok (.eq (.lit 0) (.lit 0)) := rfl
example : signedEnsures "forall (int8 i) i < 128" =
    .ok (.all (2 ^ 8) (.lt (.signed 8 (.bound 0)) (.lit 128))) := rfl
example : signedEnsures "deltas[msg.sender] == d" =
    .error "line 1, column 58: 'deltas': only mappings from address to uint256 are supported" := rfl
example : signedEnsures "type(bool).min == 0" =
    .error "line 1, column 58: type(bool).min needs an integer type" := rfl

-- Ghost variables, invariants, updates and sums. An invariant reads the state after (`false`), a sum
-- is read before or after the call like a state variable, a ghost variable is its value before the
-- call, and a function that does not update a ghost variable keeps it.
example : (checkText iface "spec C { ghost uint256 paid = 0; ghost uint calls = 1; invariant sum(balances) <= paid && calls > 0; function f() { update paid = paid + msg.value; update calls = calls + 1; ensures sum(balances) == old(sum(balances)) + msg.value; } function g(uint256 x, address a) { } function h(address a) { update calls = calls + 1; } }").map
      (fun c => (c.ghosts, c.invariant, c.functions.map fun f => (f.updates, f.ensures))) =
    .ok ([("paid", 0), ("calls", 1)], .and (.le (.sum false 2) (.ghost 0)) (.lt (.lit 0) (.ghost 1)), [
      ([.add (.ghost 0) .value, .add (.ghost 1) (.lit 1)], .eq (.sum false 2) (.add (.sum true 2) .value)),
      ([.ghost 0, .ghost 1], .tt),
      ([.ghost 0, .add (.ghost 1) (.lit 1)], .tt)]) := rfl

-- Without ghost variables or invariants, there are none.
example : (checkText iface "spec C { function f() { } function g(uint256 x, address a) { } function h(address a) { } }").map (fun c => (c.ghosts, c.invariant)) =
    .ok ([], .tt) := rfl

-- Errors in ghost variables, invariants, updates and sums.
example : err "spec C { ghost uint256 n = 0; function g(uint256 x, address a) { ensures n == 0; } function f() { } function h(address a) { } }" =
    "line 1, column 66: the ghost variable 'n' can only be read in an invariant or an update" := rfl
example : err "spec C { invariant msg.sender == keeper; function f() { } function g(uint256 x, address a) { } function h(address a) { } }" =
    "line 1, column 10: msg.sender is not part of the state: an invariant cannot read it" := rfl
example : err "spec C { invariant x > 0; function f() { } function g(uint256 x, address a) { } function h(address a) { } }" =
    "line 1, column 10: unknown name 'x'" := rfl
example : err "spec C { invariant old(total) == 0; function f() { } function g(uint256 x, address a) { } function h(address a) { } }" =
    "line 1, column 10: old(...) is only allowed in ensures and update" := rfl
example : err "spec C { invariant total; function f() { } function g(uint256 x, address a) { } function h(address a) { } }" =
    "line 1, column 10: an invariant must be a proposition, not a number" := rfl
example : err "spec C { invariant sum(total) == 0; function f() { } function g(uint256 x, address a) { } function h(address a) { } }" =
    "line 1, column 10: 'total' is not a mapping" := rfl
example : err "spec C { invariant sum(ids) == 0; function f() { } function g(uint256 x, address a) { } function h(address a) { } }" =
    "line 1, column 10: 'ids': only mappings from address to uint256 are supported" := rfl
example : err "spec C { function f() { update n = 1; } function g(uint256 x, address a) { } function h(address a) { } }" =
    "line 1, column 25: unknown ghost variable 'n'" := rfl
example : err "spec C { ghost uint256 n = 0; function f() { update n = 1; update n = 2; } function g(uint256 x, address a) { } function h(address a) { } }" =
    "line 1, column 60: the ghost variable 'n' is updated twice" := rfl
example : err "spec C { ghost uint256 n = 0; function f() { update n = true; } function g(uint256 x, address a) { } function h(address a) { } }" =
    "line 1, column 46: the value of a ghost variable must be a number, not a proposition" := rfl
example : err "spec C { ghost uint256 n = 0; ghost uint256 n = 1; function f() { } function g(uint256 x, address a) { } function h(address a) { } }" =
    "line 1, column 31: the ghost variable 'n' is declared twice" := rfl
example : err "spec C { ghost uint256 total = 0; function f() { } function g(uint256 x, address a) { } function h(address a) { } }" =
    "line 1, column 10: the ghost variable 'total' has the name of a state variable" := rfl
example : err "spec C { ghost bool n = 0; function f() { } function g(uint256 x, address a) { } function h(address a) { } }" =
    "line 1, column 10: only uint256 ghost variables are supported, not bool" := rfl
example : err "spec C { ghost uint256 x = 0; function f() { } function g(uint256 x, address a) { } function h(address a) { } }" =
    "line 1, column 48: the parameter 'x' has the name of a ghost variable" := rfl
example : err "spec C { ghost uint256 n = 0; function f() { } function g(uint256 x, address a) { ensures forall (address n) n == a; } function h(address a) { } }" =
    "line 1, column 83: the name 'n' is already used" := rfl
example : err "spec C { ghost uint256 n = 0x10000000000000000000000000000000000000000000000000000000000000000; function f() { } function g(uint256 x, address a) { } function h(address a) { } }" =
    "line 1, column 10: the initial value of the ghost variable 'n' is not a uint256" := rfl

-- `receive` and `fallback` need a block each. The one of `fallback` covers the calls that no selector
-- and no `receive` handles.
def errUnselected (unselected : List Syntax.Unselected) (text : String) : String :=
  match checkText
      { contract := "C", vars := [],
        selectors := [("f()", 1), ("g()", 2)], unselected := unselected } text with
  | .ok c => s!"ok: {repr (c.functions.map (·.entry))}"
  | .error e => e

#guard errUnselected [.fallback, .receive] "spec C { function f() { } receive() { } fallback() { } function g() { } }" ==
  s!"ok: {repr [Entry.selector 1, .receive, .fallback [1, 2] true, .selector 2]}"
#guard errUnselected [.fallback] "spec C { function f() { } fallback() { } function g() { } }" ==
  s!"ok: {repr [Entry.selector 1, .fallback [1, 2] false, .selector 2]}"
#guard errUnselected [.receive] "spec C { function f() { } function g() { } }" ==
  "line 1, column 6: the `receive` function has no specification: write receive() { ... }"
#guard errUnselected [] "spec C { function f() { } function g() { } receive() { } }" ==
  "line 1, column 44: the contract has no `receive` function"
#guard errUnselected [.receive] "spec C { receive() { } function f() { } function g() { } receive() { } }" ==
  "line 1, column 58: the function receive() is specified twice"
#guard errUnselected [.receive] "spec C { receive() { ensures result == 0; } function f() { } function g() { } }" ==
  "line 1, column 22: result needs a function that returns a value"
#guard (match checkText
    { contract := "C", vars := [],
      selectors := [("receive()", 1)], unselected := [.receive] }
    "spec C { receive() { } function receive() { } }" with
  | .ok _ => "ok"
  | .error e => e) ==
  "line 1, column 10: the contract also has a function named receive(): a specification cannot tell the two apart"

-- Errors at the contract's name: another contract, or a function left out. An empty specification
-- is not met by every contract: it is an error unless the contract has no function.
example : err "spec D { function f() { } }" =
    "line 1, column 6: this specification is for 'D', but the contract is 'C'" := rfl
example : err "spec C { function f() { } function h(address a) { } }" =
    "line 1, column 6: the function g(uint256,address) has no specification" := rfl
example : err "// comment\nspec C { }" = "line 2, column 6: the function f() has no specification" := rfl

-- A mapping inside a mapping, `allowance` in slot 1 of 3, next to a mapping (slot 0) and an address.
def nestedIface : Interface :=
  { contract := "C"
    vars := [⟨"balances", .mapping .address (.uint 256)⟩,
    ⟨"allowance", .mapping .address (.mapping .address (.uint 256))⟩, ⟨"owner", .address⟩,
    ⟨"ids", .mapping .address (.mapping (.uint 256) (.uint 256))⟩]
    selectors := [("f(address,uint256)", 1)]
    unselected := [] }

/-- What the statement of `f(address to, uint256 x)` with the clauses `clauses` assumes of the slots of
nested entries, and its `ensures`. -/
def nestedOf (clauses : String) : Except String (Formula × Formula) :=
  (checkText nestedIface ("spec C { function f(address to, uint256 x) { " ++ clauses ++ " } }")).map
    fun c => (c.functions.map fun f => (f.slots, f.ensures)).headD (.ff, .ff)

def nestedErr (text : String) : String :=
  match checkText nestedIface text with
  | .ok _ => "ok"
  | .error e => e

-- An entry, after and before the call: one entry, about which one property is assumed.
example : nestedOf "ensures allowance[msg.sender][to] == old(allowance[msg.sender][to]) + x;" =
    .ok (.apart 4 1 .sender (.param 0),
      .eq (.nested false 1 .sender (.param 0)) (.add (.nested true 1 .sender (.param 0)) (.param 1))) :=
  rfl

-- Two entries, from any clauses, are also distinct. A state variable as a key is read before the call.
example : nestedOf "reverts_if allowance[owner][to] < x; ensures allowance[to][msg.sender] == 0;" =
    .ok (.and (.apart 4 1 (.field true ⟨2, 0, 20⟩) (.param 0)) (.and (.apart 4 1 (.param 0) .sender)
        (.distinct 1 (.param 0) .sender 1 (.field true ⟨2, 0, 20⟩) (.param 0))),
      .eq (.nested false 1 (.param 0) .sender) (.lit 0)) := rfl

-- Under a `forall`, what is assumed of the entry of each value is said inside: it is apart, and
-- distinct from the entry with keys the call determines.
example : nestedOf "ensures allowance[msg.sender][to] == x; ensures forall (address a) forall (address b)
      a != msg.sender || b != to ==> allowance[a][b] == old(allowance[a][b]);" =
    .ok (.apart 4 1 .sender (.param 0), .and (.eq (.nested false 1 .sender (.param 0)) (.param 1))
      (.all (2 ^ 160) (.all (2 ^ 160) (.imp (.apart 4 1 (.bound 1) (.bound 0))
        (.imp (.distinct 1 (.bound 1) (.bound 0) 1 .sender (.param 0))
          (.imp (.or (.not (.eq (.bound 1) .sender)) (.not (.eq (.bound 0) (.param 0))))
            (.eq (.nested false 1 (.bound 1) (.bound 0)) (.nested true 1 (.bound 1) (.bound 0))))))))) := rfl

-- Without such an entry nothing is assumed.
example : nestedOf "ensures balances[to] == x;" =
    .ok (.tt, .eq (.entry false 0 (.param 0)) (.param 1)) := rfl

-- `address(0)` can be a key, and an entry named twice is one entry.
example : nestedOf "ensures allowance[address(0)][to] == 0; ensures allowance[address(0)][to] <= x;" =
    .ok (.apart 4 1 (.lit 0) (.param 0), .and (.eq (.nested false 1 (.lit 0) (.param 0)) (.lit 0))
      (.le (.nested false 1 (.lit 0) (.param 0)) (.param 1))) := rfl

example : nestedErr "spec C { function f(address to, uint256 x) { ensures allowance[to] == 0; } }" =
    "line 1, column 46: 'allowance' is a mapping inside a mapping: only its entries allowance[a][b] can be read" := rfl
example : nestedErr "spec C { invariant sum(allowance) == 0; }" =
    "line 1, column 10: 'allowance' is a mapping inside a mapping: only its entries allowance[a][b] can be read" := rfl
example : nestedErr "spec C { function f(address to, uint256 x) { ensures balances[to][to] == 0; } }" =
    "line 1, column 46: 'balances' takes one key, not two" := rfl
example : nestedErr "spec C { function f(address to, uint256 x) { ensures owner[to][to] == 0; } }" =
    "line 1, column 46: 'owner' is not a mapping" := rfl
example : nestedErr "spec C { function f(address to, uint256 x) { ensures ids[to][x] == 0; } }" =
    "line 1, column 46: 'ids': only mappings from address to address to uint256 are supported" := rfl
example : nestedErr "spec C { function f(address to, uint256 x) { ensures allowance[to][x] == 0; } }" =
    "line 1, column 46: a key of 'allowance' must be an address, not a number" := rfl
example : nestedErr "spec C { function f(address to, uint256 x) { ensures allowance[to][x == 0 ? to : owner] == 0; } }" =
    "line 1, column 46: a key of 'allowance' must be msg.sender, address(this), address(0), a parameter, a state variable, an immutable or a forall variable" := rfl
example : nestedErr "spec C { function f(address to, uint256 x) { ensures allowance[to][to][to] == 0; } }" =
    "line 1, column 46: only a state variable can be indexed" := rfl
example : nestedErr "spec C { function f(address to, uint256 x) { reverts_if forall (address a) allowance[a][to] == 0; } }" =
    "line 1, column 46: a forall variable can be a key of 'allowance' only in ensures" := rfl
example : nestedErr "spec C { invariant forall (address a) allowance[a][a] == 0; }" =
    "line 1, column 10: an invariant cannot read an entry of 'allowance', a mapping inside a mapping" := rfl

/-! ## Immutables and the contract's address -/

/-- A contract with the state variable `total` and an immutable of each kind of type. -/
def immutableIface : Interface where
  contract := "C"
  vars := [⟨"total", .uint 256⟩, ⟨"allowance", .mapping .address (.mapping .address (.uint 256))⟩]
  selectors := [("f(uint256)", 1)]
  unselected := []
  immutables := [⟨"self", .address, 3⟩, ⟨"cap", .uint 256, 5⟩, ⟨"tick", .int 24, 7⟩,
    ⟨"tag", .fixedBytes 4, 9⟩, ⟨"hash", .fixedBytes 32, 11⟩, ⟨"on", .bool, 13⟩]
  ownAddress := true

def immutableEnsures (e : String) : Except String Formula :=
  (checkText immutableIface ("spec C { function f(uint256 x) { ensures " ++ e ++ "; } }")).map
    fun c => (c.functions.map (·.ensures)).headD .ff

/-- The word that names the immutable with the number `id`: one or two ASCII digits, left-aligned. -/
def nameWord (id : Nat) : Nat :=
  if id < 10 then (48 + id) * 2 ^ 248 else (49 * 256 + 48 + id % 10) * 2 ^ 240

example : immutableEnsures "self == address(this)" =
    .ok (.eq (.immutableField ⟨nameWord 3, 0, 20⟩) .self) := by kernel_rfl
example : immutableEnsures "total <= cap" =
    .ok (.le (.word false 0) (.immutable (nameWord 5))) := by kernel_rfl
example : immutableEnsures "tick < 0" =
    .ok (.lt (.signed 24 (.immutableField ⟨nameWord 7, 0, 3⟩)) (.lit 0)) := by kernel_rfl
-- a `bytes4` is at the high end of its word
example : immutableEnsures "tag == tag && hash == hash" =
    .ok (.and (.eq (.immutableField ⟨nameWord 9, 28, 4⟩) (.immutableField ⟨nameWord 9, 28, 4⟩))
      (.eq (.immutable (nameWord 11)) (.immutable (nameWord 11)))) := by kernel_rfl
example : immutableEnsures "on" = .ok (.isTrue (.immutable (nameWord 13))) := by kernel_rfl
-- the same before and after the call
example : immutableEnsures "old(cap) == cap" =
    .ok (.eq (.immutable (nameWord 5)) (.immutable (nameWord 5))) := by kernel_rfl
-- both can be a key of a nested mapping
example : immutableEnsures "allowance[address(this)][self] == 0" =
    .ok (.eq (.nested false 1 .self (.immutableField ⟨nameWord 3, 0, 20⟩)) (.lit 0)) := by kernel_rfl

def immutableErr (i : Interface) (text : String) : String :=
  match checkText i text with
  | .ok _ => "ok"
  | .error e => e

example : immutableErr immutableIface
    "spec C { invariant self == address(this) && total <= cap; function f(uint256 x) { } }" = "ok" := by
  kernel_rfl
example : immutableErr { immutableIface with ownAddress := false }
    "spec C { function f(uint256 x) { requires msg.sender != address(this); } }" =
    "line 1, column 34: address(this) needs an interface that says that the contract's address matters" := by
  kernel_rfl
-- a name is declared once
example : immutableErr immutableIface "spec C { function f(uint256 cap) { } }" =
    "line 1, column 10: the parameter 'cap' has the name of an immutable" := by kernel_rfl
example : immutableErr immutableIface "spec C { ghost uint256 cap = 0; function f(uint256 x) { } }" =
    "line 1, column 10: the ghost variable 'cap' has the name of an immutable" := by kernel_rfl
example : immutableErr immutableIface
    "spec C { function f(uint256 x) returns (uint256 cap, bool b) { } }" =
    "line 1, column 10: the return value 'cap' has the name of an immutable" := by kernel_rfl
example : immutableErr immutableIface "spec C { function f(uint256 x) { ensures cap[msg.sender] == 0; } }" =
    "line 1, column 34: 'cap' is not a mapping" := by kernel_rfl
-- private ones of a contract and its base contract may share a name, with a state variable too
example : immutableErr { immutableIface with immutables := [⟨"cap", .uint 256, 5⟩, ⟨"cap", .uint 8, 7⟩] }
    "spec C { function f(uint256 x) { ensures cap == 0; } }" =
    "line 1, column 34: 'cap' is the name of several state variables, of the contract and of the \
      contracts it inherits from" := by kernel_rfl
example : immutableErr { immutableIface with immutables := [⟨"total", .uint 256, 5⟩] }
    "spec C { function f(uint256 x) { ensures total == 0; } }" =
    "line 1, column 34: 'total' is the name of several state variables, of the contract and of the \
      contracts it inherits from" := by kernel_rfl

/-! ## Structs -/

/-- `limits` takes slots 0 and 1 (`maxDebt` and `paused` share slot 0), `epoch` slot 2, `positions` slot 3
and `rates` slot 4. A `Position` takes two slots. -/
def structIface : Interface where
  contract := "C"
  vars := [⟨"limits", .struct "C.Limits"⟩, ⟨"epoch", .uint 64⟩,
    ⟨"positions", .mapping .address (.struct "C.Position")⟩,
    ⟨"rates", .mapping .address (.uint 256)⟩]
  selectors := [("f((uint128,bool,address),address)", 1), ("p(address)", 2)]
  unselected := []
  structs := [⟨"C.Limits", [⟨"maxDebt", .uint 128⟩, ⟨"paused", .bool⟩, ⟨"keeper", .address⟩]⟩,
    ⟨"C.Dates", [⟨"opened", .uint 64⟩]⟩,
    ⟨"C.Position", [⟨"amount", .uint 256⟩, ⟨"debt", .uint 128⟩, ⟨"dates", .struct "C.Dates"⟩]⟩,
    ⟨"Lib.Limits", [⟨"x", .bool⟩]⟩]

/-- The specification of both functions of `structIface`, with `clause` in `f` and `getter` in `p`. -/
def structSpec (clause : String) (getter : String := "") : Except String Checked :=
  checkText structIface ("spec C { function f(C.Limits next, address a) { " ++ clause ++
    " } function p(address who) returns (Position) { " ++ getter ++ " } }")

/-- The first `ensures` of `structSpec`, for the function `f`. -/
def structEnsures (e : String) : Except String Formula :=
  (structSpec ("ensures " ++ e ++ ";")).map fun c => (c.functions.map (·.ensures)).headD .ff

/-- Whether `msg` is the error of checking the `ensures` clause `e` of `f`, at the clause. -/
def structErr (e msg : String) : Bool :=
  match structEnsures e with
  | .ok _ => false
  | .error e => e == "line 1, column 49: " ++ msg

-- A member of a state variable is a variable, and one of a parameter is a parameter.
example : structEnsures "limits.maxDebt == next.maxDebt && limits.paused == next.paused && limits.keeper == a" =
    .ok (.and (.and (.eq (.field false ⟨0, 0, 16⟩) (.param 0))
      (.iff (.isTrue (.field false ⟨0, 16, 1⟩)) (.isTrue (.param 1))))
      (.eq (.field false ⟨1, 0, 20⟩) (.param 3))) := rfl

-- A member of an entry is read from its slot of the struct, whole or packed, also in a struct inside it.
example : structEnsures "positions[a].amount == old(positions[msg.sender].debt) + positions[a].dates.opened" =
    .ok (.eq (.member false 3 (.param 3) 0)
      (.add (.memberField true 3 .sender ⟨1, 0, 16⟩) (.memberField false 3 (.param 3) ⟨2, 0, 8⟩))) := rfl

-- The parameters and return values are the members; the signature has the tuple; the slots of the members
-- of positions are assumed not to collide.
example : (structSpec "" "ensures result.debt == positions[who].debt;").map
      (fun c => (c.slotsHyp, c.membersHyp, c.functions.map fun f =>
        (f.written, f.params.map (·.name), f.returns, f.ensures))) =
    .ok (some 5, some 3, [
      (some "f((uint128,bool,address),address)", ["next.maxDebt", "next.paused", "next.keeper", "a"], [], .tt),
      (none, ["who"], [.uint 256, .uint 128, .uint 64],
        .eq (.result 1) (.memberField false 3 (.param 0) ⟨1, 0, 16⟩))]) := rfl

-- The name of a struct as the return value is not `result`, but `result.x` is still its member.
example : (checkText structIface "spec C { function p(address who) returns (Position now) {
      ensures now.amount == result.amount; }
      function f(C.Limits next, address a) { } }").map (fun c => (c.functions.map (·.ensures)).headD .ff) =
    .ok (.eq (.result 0) (.result 0)) := rfl

-- Without a mapping to a struct of several slots, nothing is assumed of its members.
example : (checkText { structIface with vars := [⟨"m", .mapping .address (.struct "C.Dates")⟩],
                                        selectors := [] } "spec C { }").map
      (fun c => (c.slotsHyp, c.membersHyp)) = .ok (some 1, none) := rfl

example : structErr "limits == next"
    "'limits' is a struct: name one of its members, such as limits.maxDebt" := rfl
example : structErr "next == limits"
    "'next' is a struct: name one of its members, such as next.maxDebt" := rfl
example : structErr "limits.max == 0" "unknown name 'limits.max'" := rfl
example : structErr "positions[a] == 0" "'positions' is a mapping to a struct: only the members of its \
    entries, positions[a].x, can be read" := rfl
example : structErr "positions[a].rate == 0" "the struct in 'positions' has no member 'rate'" := rfl
example : structErr "positions[a].dates == 0"
    "'dates' is a struct: name one of its members, such as positions[a].dates.opened" := rfl
example : structErr "positions[epoch].debt == 0"
    "the key of 'positions' must be an address, not a number" := rfl
example : structErr "rates[a].debt == 0"
    "the entries of 'rates' are not structs: they have no members" := rfl
example : structErr "a.debt == 0" "unknown name 'a.debt'" := rfl
example : structErr "result.debt == 0"
    "result has members only for a function that returns one value, a struct" := rfl
example : structErr "msg.sender.debt == 0" "only a state variable, an entry m[k], a parameter and a return \
    value have members" := rfl
example : structErr "forall (address next) rates[next] == 0" "the name 'next' is already used" := rfl
example : structErr "forall (address limits) rates[limits] == 0" "the name 'limits' is already used" := rfl
example : (structSpec "" "ensures result == 0;").toOption.isNone = true := rfl

/-- The error of checking `text` against `structIface`. -/
def structTextErr (text : String) : String :=
  match checkText structIface text with
  | .ok _ => "ok"
  | .error e => e

-- The name of a struct: one that two of them share needs the whole of it.
example : structTextErr "spec C { function f(Limits next, address a) { } }" =
    "line 1, column 10: 'Limits' is the name of several structs: write one of C.Limits, Lib.Limits" := rfl
example : structTextErr "spec C { function f(Limit next, address a) { } }" =
    "line 1, column 10: unknown type 'Limit': no struct of the contract's state variables, parameters or \
      return values has this name" := rfl
example : structTextErr "spec C { function f(Lib.Limits next, address a) { } }" =
    "line 1, column 10: the contract has no function f((bool),address)" := rfl
example : structTextErr "spec C { function p(address limits) { } }" =
    "line 1, column 10: the parameter 'limits' has the name of a state variable" := rfl

/-! ## Events -/

def eventIface : Interface where
  contract := "C"
  vars := [⟨"total", .uint 256⟩, ⟨"m", .mapping .address (.mapping .address (.uint 256))⟩]
  selectors := [("f(address,int8,bytes4)", 1)]
  unselected := []
  events := [⟨"Moved", [⟨some .address, true⟩, ⟨some (.uint 128), false⟩], false, 7⟩,
    ⟨"Noted", [⟨some (.int 8), false⟩, ⟨some (.fixedBytes 4), true⟩, ⟨some .bool, false⟩], true, 8⟩,
    ⟨"Text", [⟨none, false⟩], false, 9⟩,
    ⟨"Twice", [⟨some .address, true⟩], false, 10⟩, ⟨"Twice", [⟨some (.uint 256), true⟩], false, 11⟩,
    ⟨"Twice", [], false, 12⟩]

/-- `f(address to, int8 d, bytes4 tag) returns (uint256 r)` with the clauses `clauses`. -/
def eventSpec (clauses : String) : Except String Checked :=
  checkText eventIface ("spec C { function f(address to, int8 d, bytes4 tag) returns (uint256 r) { " ++
    clauses ++ " } }")

def emitsOf (clauses : String) : Except String (List EmitSpec) :=
  (eventSpec clauses).map fun c => c.functions.flatMap (·.emits)

def emitsErr (clauses : String) : String :=
  match eventSpec clauses with
  | .ok _ => "ok"
  | .error e => e

-- In order, with the first topic unless the event is `anonymous`. The value of an argument is the
-- innermost bound variable; the arguments and the condition are read after the call.
example : emitsOf "emits Moved(to, r + old(total)) if total > 0; emits Noted(d, tag, r == 0);" = .ok [
    ⟨some 7, [⟨.address, true, .eq (.bound 0) (.param 0)⟩,
      ⟨.uint 128, false, .eq (.bound 0) (.add (.result 0) (.word true 0))⟩], .lt (.lit 0) (.word false 0)⟩,
    ⟨none, [⟨.int 8, false, .eq (.signed 8 (.bound 0)) (.signed 8 (.param 1))⟩,
      ⟨.fixedBytes 4, true, .eq (.bound 0) (.param 2)⟩,
      ⟨.bool, false, .iff (.isTrue (.bound 0)) (.eq (.result 0) (.lit 0))⟩], .tt⟩] := by kernel_rfl
-- A variable of a `forall` in an argument is not the argument's value.
example : emitsOf "emits Noted(d, tag, forall (address a) a == to);" = .ok [
    ⟨none, [⟨.int 8, false, .eq (.signed 8 (.bound 0)) (.signed 8 (.param 1))⟩,
      ⟨.fixedBytes 4, true, .eq (.bound 0) (.param 2)⟩,
      ⟨.bool, false, .iff (.isTrue (.bound 0)) (.all (2 ^ 160) (.eq (.bound 0) (.param 0)))⟩], .tt⟩] := by
  kernel_rfl
-- The slots of the entries `m[a][b]` that a clause names are kept apart, as for `ensures`.
example : (eventSpec "emits Moved(to, m[to][msg.sender]);").map (·.functions.map (·.slots))
    = (eventSpec "ensures m[to][msg.sender] == 0;").map (·.functions.map (·.slots)) := by kernel_rfl

example : emitsErr "emits Gone(to);" =
    "line 1, column 75: the contract has no event 'Gone'" := by kernel_rfl
example : emitsErr "emits Moved(to);" =
    "line 1, column 75: the event 'Moved' has 2 parameters, not 1" := by kernel_rfl
example : emitsErr "emits Moved(5, 5);" =
    "line 1, column 75: argument 1 of 'Moved' must be an address, not a number" := by kernel_rfl
example : emitsErr "emits Text(5);" = "line 1, column 75: parameter 1 of the event 'Text' has a \
    type that a specification cannot describe" := by kernel_rfl
-- Events of the same name are told apart by the number of their parameters only.
example : (emitsOf "emits Twice();").map (·.map (·.topic)) = .ok [some 12] := by kernel_rfl
example : emitsErr "emits Twice(to);" = "line 1, column 75: 'Twice' is the name of several \
    events with 1 parameter, which a specification cannot tell apart" := by kernel_rfl
example : emitsErr "emits Twice(to, to);" =
    "line 1, column 75: no event 'Twice' has 2 parameters" := by kernel_rfl
example : emitsErr "emits Twice() if to;" =
    "line 1, column 75: a clause must be a proposition, not an address" := by kernel_rfl

end RatsolTest.Spec.Resolve
