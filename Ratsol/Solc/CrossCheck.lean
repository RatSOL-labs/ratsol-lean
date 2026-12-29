import Ratsol.Solc.StandardJson

/-!
# Cross-checking Lean's layout and selectors with `solc`

For a contract read from `solc`'s output (`Ratsol.Solc.Contract`), `check` recomputes in Lean what
`solc` reported, from the declarations in the AST alone, and compares:

- storage: `Ratsol.Layout.layout` of the state variables against `storageLayout`, variable by
  variable: name, type, slot, offset and size. A struct is compared member by member, both as a variable
  and as the value of a mapping;
- selectors: `Ratsol.Abi.selector` of each function's signature against `methodIdentifiers`, and the
  two lists of functions against each other, so that a function missing on either side is reported;
- events: `Ratsol.Abi.eventTopic` of each event's signature against the topic in the AST.

`checkExpected` compares what a Lean development wrote by hand about the contract (`Expected`: the
state variables, the selector constants its theorems use and its events) with the same output.

Agreement is evidence, not proof: `solc` and Lean compute the same thing independently. The selector
check runs compiled code (native keccak256), so it is run by `lake exe crossCheck`, not by the
kernel.
-/

namespace Ratsol.Solc

open Ratsol.Abi Ratsol.Layout

/-- One comparison: whether Lean and `solc` agree, and what was compared. -/
structure Finding where
  ok : Bool
  message : String
  deriving Repr

def Finding.render (f : Finding) : String := (if f.ok then "OK   " else "DIFF ") ++ f.message

private def describePlaced (p : Placed) : String :=
  s!"{p.name}: {p.type.name}, slot {p.slot}, offset {p.offset}, {p.size} bytes"

private def describeEntry (e : StorageEntry) : String :=
  s!"{e.label}: {e.typeLabel}, slot {e.slot}, offset {e.offset}, {e.size} bytes"

/-- A selector as `0x` and 8 hexadecimal digits. -/
def selectorHex (n : Nat) : String :=
  let digits := Nat.toDigits 16 n
  "0x" ++ String.ofList (List.replicate (8 - digits.length) '0' ++ digits)

/-- Lean's places `lean` against `solc`'s `reported`, one by one. -/
def comparePlaces (lean : List Placed) (reported : List StorageEntry) : List Finding :=
  let pairs := lean.zip reported
  let same := pairs.map fun (p, e) =>
    let ok := p.name == e.label && p.type.name == e.typeLabel && p.slot == e.slot &&
      p.offset == e.offset && p.size == e.size
    if ok then ⟨true, s!"storage {describePlaced p}"⟩
    else ⟨false, s!"storage Lean {describePlaced p} / solc {describeEntry e}"⟩
  let extraLean := (lean.drop pairs.length).map fun p =>
    ⟨false, s!"storage Lean {describePlaced p} / solc: no such variable"⟩
  let extraSolc := (reported.drop pairs.length).map fun e =>
    ⟨false, s!"storage solc {describeEntry e} / Lean: no such variable"⟩
  same ++ extraLean ++ extraSolc

/-- Lean's layout of the members of each struct in storage against `storageLayout.types`. A mapping's
values are not in the list of variables, so this is where the members of a struct in a mapping are
compared. A struct in a mapping that `solc` does not report is a difference. -/
def checkStructs (c : Contract) : List Finding :=
  let reported := c.reported.structs.flatMap fun (label, size, members) =>
    match c.decls.structs.find? (fun s => (SolType.struct s.name).name == label) with
    | none => [⟨false, s!"storage solc {label} / Lean: no such struct"⟩]
    | some s =>
      let lean := (structLayout c.decls.structs s.name).getD []
      let prefixed (x : String) := label ++ "." ++ x
      let bytes := 32 * slotCount lean
      (if bytes == size then ⟨true, s!"storage {label}: {size} bytes"⟩
        else ⟨false, s!"storage {label}: Lean {bytes} bytes / solc {size} bytes"⟩) ::
      comparePlaces (lean.map fun p => { p with name := prefixed p.name })
        (members.map fun e => { e with label := prefixed e.label })
  let rec value : SolType → Option String
    | .mapping _ v => value v
    | .struct s => some (SolType.struct s).name
    | _ => none
  let missing := (expand c.decls.structs c.decls.vars).filterMap fun d => do
    let label ← value d.type
    if c.reported.structs.any (·.1 == label) then none
    else some ⟨false, s!"storage {d.name}: solc reports no members of {label}"⟩
  reported ++ missing

/-- Lean's layout of the declared variables against `storageLayout`. -/
def checkStorage (c : Contract) : List Finding :=
  comparePlaces (layout c.decls.vars c.decls.structs) c.reported.storage ++ checkStructs c

/-- Lean's selector of every declared function against `methodIdentifiers`, both ways. -/
def checkMethods (c : Contract) : List Finding :=
  let sigs := c.decls.functions.map Function.signature
  let declared := sigs.map fun sig =>
    let lean := selector sig
    match c.reported.methods.lookup sig with
    | some reported =>
      if lean == reported then ⟨true, s!"selector {sig} = {selectorHex lean}"⟩
      else ⟨false, s!"selector {sig}: Lean {selectorHex lean} / solc {selectorHex reported}"⟩
    | none => ⟨false, s!"selector {sig}: declared, but not in solc's methodIdentifiers"⟩
  let undeclared := c.reported.methods.filterMap fun (sig, n) =>
    if sigs.contains sig then none
    else some ⟨false, s!"selector {sig} = {selectorHex n}: in solc's methodIdentifiers, but not declared"⟩
  declared ++ undeclared

/-- Lean's topic of every event against the one `solc` gives, except for an event with a parameter outside
the subset, whose signature Lean does not have. -/
def checkEvents (c : Contract) : List Finding :=
  c.events.filterMap fun e => e.signature?.map fun sig =>
    let hex (n : Nat) := String.ofList (Nat.toDigits 16 n)
    let lean := eventTopic sig
    if lean == e.topic then ⟨true, s!"event {sig} = 0x{hex lean}"⟩
    else ⟨false, s!"event {sig}: Lean 0x{hex lean} / solc 0x{hex e.topic}"⟩

/-- Every comparison for contract `c`. -/
def check (c : Contract) : List Finding := checkStorage c ++ checkMethods c ++ checkEvents c

/-- What a Lean development states by hand about a contract: its state variables, the selector
constants its theorems use, with the signature each one stands for, and its events, if its specification
speaks of them. -/
structure Expected where
  vars : List Decl
  selectors : List (String × Nat)
  /-- The structs, as in `Declarations.structs`. -/
  structs : List StructDecl := []
  events : List Event := []

/-- The hand-written facts against the contract's declarations and selectors. -/
def checkExpected (c : Contract) (e : Expected) : List Finding :=
  let vars : Finding :=
    if e.vars == c.decls.vars then ⟨true, s!"Lean declarations = AST: {(e.vars.map (·.name))}"⟩
    else ⟨false, s!"Lean declarations {repr e.vars} / AST {repr c.decls.vars}"⟩
  let sigs := c.decls.functions.map Function.signature
  let structs : List Finding :=
    if e.structs == c.decls.structs then
      if e.structs.isEmpty then [] else [⟨true, s!"Lean structs = AST: {(e.structs.map (·.name))}"⟩]
    else [⟨false, s!"Lean structs {repr e.structs} / AST {repr c.decls.structs}"⟩]
  let events := e.events.map fun ev =>
    if c.events.contains ev then ⟨true, s!"Lean event {ev.name} = AST"⟩
    else ⟨false, s!"Lean event {repr ev} / AST {repr (c.events.filter (·.name == ev.name))}"⟩
  vars :: structs ++ events ++ e.selectors.map fun (sig, n) =>
    if !sigs.contains sig then ⟨false, s!"constant for {sig}: no such function in the AST"⟩
    else if selector sig == n then ⟨true, s!"constant {selectorHex n} = selector {sig}"⟩
    else ⟨false, s!"constant {selectorHex n} for {sig}: its selector is {selectorHex (selector sig)}"⟩

end Ratsol.Solc
