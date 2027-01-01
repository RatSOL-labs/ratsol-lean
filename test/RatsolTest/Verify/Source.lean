import Ratsol.Verify.Source

/-!
# The interface as written in the generated Lean file

`interfaceTerm` prints the interface the generated file states the theorem with. The printed text
must be Lean that means the same interface: below, it is pasted back as a term and compared with the
original by `rfl`. The whole generated file is checked end to end by `ratsol verify`.

The file must not contain the source unit's name: a name can contain the characters
that end a comment.
-/

namespace RatsolTest.Verify.Source

open Ratsol.Verify Ratsol.Spec Ratsol.Abi

/-- An interface with every kind of state variable type. -/
def sample : Interface :=
  { contract := "Vault"
    vars := [⟨"balances", .mapping .address (.uint 256)⟩, ⟨"low", .uint 128⟩, ⟨"keeper", .address⟩,
    ⟨"frozen", .bool⟩]
    selectors := [("deposit()", 0xd0e30db0), ("balances(address)", 0x27e235e3)]
    unselected := [.receive, .fallback] }

#guard interfaceTerm sample ==
  "{ contract := \"Vault\", vars := [{ name := \"balances\", type := Ratsol.Abi.SolType.mapping \
  (Ratsol.Abi.SolType.address) (Ratsol.Abi.SolType.uint 256) }, { name := \"low\", type := \
  Ratsol.Abi.SolType.uint 128 }, { name := \"keeper\", type := Ratsol.Abi.SolType.address }, \
  { name := \"frozen\", type := Ratsol.Abi.SolType.bool }], selectors := [(\"deposit()\", \
  3504541104), (\"balances(address)\", 669136355)], unselected := [.receive, .fallback] }"

-- the printed text, pasted back
example : ({ contract := "Vault",
             vars := [{ name := "balances", type := Ratsol.Abi.SolType.mapping
                          (Ratsol.Abi.SolType.address) (Ratsol.Abi.SolType.uint 256) },
                      { name := "low", type := Ratsol.Abi.SolType.uint 128 },
                      { name := "keeper", type := Ratsol.Abi.SolType.address },
                      { name := "frozen", type := Ratsol.Abi.SolType.bool }],
             selectors := [("deposit()", 3504541104), ("balances(address)", 669136355)],
             unselected := [.receive, .fallback] } :
    Interface) = sample := rfl

-- a nested mapping, whose type `repr` would break over lines, stays on one line
def nested : Interface :=
  { contract := "N"
    vars := [⟨"allowance", .mapping .address (.mapping .address (.uint 256))⟩]
    selectors := []
    unselected := [] }

#guard interfaceTerm nested ==
  "{ contract := \"N\", vars := [{ name := \"allowance\", type := Ratsol.Abi.SolType.mapping \
  (Ratsol.Abi.SolType.address) (Ratsol.Abi.SolType.mapping (Ratsol.Abi.SolType.address) \
  (Ratsol.Abi.SolType.uint 256)) }], selectors := [], unselected := [] }"

-- the printed text, pasted back exactly, on its one line
example : ({ contract := "N", vars := [{ name := "allowance", type := Ratsol.Abi.SolType.mapping (Ratsol.Abi.SolType.address) (Ratsol.Abi.SolType.mapping (Ratsol.Abi.SolType.address) (Ratsol.Abi.SolType.uint 256)) }], selectors := [], unselected := [] } :
    Interface) = nested := rfl

-- the immutables and the contract's address are written only if they matter
def deployed : Interface :=
  { contract := "D", vars := [], selectors := [], unselected := [], immutables := [⟨"cap", .uint 128, 7⟩],
    ownAddress := true }

#guard interfaceTerm deployed ==
  "{ contract := \"D\", vars := [], selectors := [], unselected := [], immutables := [{ name := \"cap\", type := \
  Ratsol.Abi.SolType.uint 128, id := 7 }], ownAddress := true }"

example : ({ contract := "D", vars := [], selectors := [], unselected := [], immutables := [{ name := "cap", type := Ratsol.Abi.SolType.uint 128, id := 7 }], ownAddress := true } :
    Interface) = deployed := rfl

-- so are the structs
def withStruct : Interface :=
  { contract := "S", vars := [⟨"a", .struct "S.P"⟩], selectors := [], unselected := [],
    structs := [⟨"S.P", [⟨"x", .uint 8⟩, ⟨"y", .bool⟩]⟩] }

#guard interfaceTerm withStruct ==
  "{ contract := \"S\", vars := [{ name := \"a\", type := Ratsol.Abi.SolType.struct \"S.P\" }], selectors := [], \
  unselected := [], structs := [{ name := \"S.P\", members := [{ name := \"x\", type := Ratsol.Abi.SolType.uint \
  8 }, { name := \"y\", type := Ratsol.Abi.SolType.bool }] }] }"

example : ({ contract := "S", vars := [{ name := "a", type := Ratsol.Abi.SolType.struct "S.P" }], selectors := [], unselected := [], structs := [{ name := "S.P", members := [{ name := "x", type := Ratsol.Abi.SolType.uint 8 }, { name := "y", type := Ratsol.Abi.SolType.bool }] }] } :
    Interface) = withStruct := rfl

-- the events too, one with a parameter that a specification cannot describe
def emitting : Interface :=
  { contract := "E", vars := [], selectors := [], unselected := [],
    events := [⟨"Note", [⟨some .address, true⟩, ⟨none, false⟩], false, 9⟩, ⟨"Ping", [], true, 10⟩] }

#guard interfaceTerm emitting ==
  "{ contract := \"E\", vars := [], selectors := [], unselected := [], events := [{ name := \"Note\", \
  params := [{ type := some (Ratsol.Abi.SolType.address), indexed := true }, { type := none, indexed := \
  false }], anonymous := false, topic := 9 }, { name := \"Ping\", params := [], anonymous := true, topic := \
  10 }] }"

example : ({ contract := "E", vars := [], selectors := [], unselected := [], events := [{ name := "Note", params := [{ type := some (Ratsol.Abi.SolType.address), indexed := true }, { type := none, indexed := false }], anonymous := false, topic := 9 }, { name := "Ping", params := [], anonymous := true, topic := 10 }] } :
    Interface) = emitting := rfl

-- names that need escaping stay one string literal
#guard interfaceTerm { contract := "C\"x", vars := [], selectors := [("f\\()", 1)], unselected := [] } ==
  "{ contract := \"C\\\"x\", vars := [], selectors := [(\"f\\\\()\", 1)], unselected := [] }"

/-- Input whose source unit's name ends a comment and starts a command. -/
def hostile : Prepared :=
  { source := "x-/\n#eval 1\n/-!", name := "Vault",
    compiler := ⟨"0.8.39+commit.ce47f2c8", true, "cancun", true, 200⟩, hashes := {}, yul := "",
    spec := "", iface := sample, functions := [] }

#guard ((source hostile 1).splitOn "x-/").length == 1
#guard ((source hostile 1).splitOn "#eval").length == 1
-- the contract's name appears only in the interface's string literal
#guard ((source hostile 1).splitOn "Vault").length == 2

-- the proof may close open goals with the solver
#guard ((source hostile 1).splitOn "import Ratsol.VC.Solver\n").length == 2
#guard ((source hostile 1).splitOn "set_option ratsol.vc.solver true in\n").length == 2
#guard ((source hostile 1).splitOn "set_option Elab.async false in\ntheorem contractMeets").length == 2

/-! ## The theorem about the deployment -/

/-- The number of times `text` occurs in the file for `p`. -/
def occurrences (p : Prepared) (text : String) : Nat := ((source p 1).splitOn text).length - 1

-- without an invariant, the file does not mention the deployment
#guard occurrences hostile "contractDeploys" == 0
#guard occurrences hostile outputFile == 0

-- with one, it reads the bytecode from solc's output, and states and proves the theorem
def withInvariant : Prepared := { hostile with invariant := true }

#guard occurrences withInvariant "include_str \"Contract.json\"\n" == 1
#guard occurrences withInvariant "solc_bytecode% contractOutput \"Vault\" \"bytecode\"\n" == 1
#guard occurrences withInvariant "solc_bytecode% contractOutput \"Vault\" \"deployedBytecode\"\n" == 1
#guard occurrences withInvariant "theorem contractDeploys :\n    \
  Ratsol.Spec.DeploymentEstablishes contractInterface [] contractYul contractCreation \
  contractRuntime contractSpec := by\n  vc_deployment\n" == 1
#guard occurrences withInvariant "#report_axioms contractDeploys\n" == 1
#guard occurrences withInvariant "x-/" == 0
#guard occurrences withInvariant "#eval" == 0

-- the file without proofs starts as the other one and states the same theorems
def statementOccurrences (p : Prepared) (text : String) : Nat :=
  ((statementSource p).splitOn text).length - 1

#guard (statementSource hostile).startsWith (definitions hostile)
#guard (source hostile 1).startsWith (definitions hostile)
#guard occurrences hostile s!"theorem contractVerified :\n    {theoremStatement} :=" == 1
#guard statementOccurrences hostile s!"theorem contractVerified :\n    {theoremStatement} := sorry" == 1
#guard statementOccurrences hostile "contractDeploys" == 0
#guard statementOccurrences withInvariant (deploymentDefinitions "Vault") == 1
#guard occurrences withInvariant (deploymentDefinitions "Vault") == 1
#guard statementOccurrences withInvariant
  s!"theorem contractDeploys :\n    {deploymentStatement []} := sorry" == 1
#guard theoremNames hostile == [theoremName]
#guard theoremNames withInvariant == [theoremName, deploymentName]

-- the constructor's parameters are those of the contract
#guard occurrences { withInvariant with constructorParams := .ok [.uint 128, .address] }
  " contractInterface [Ratsol.Abi.SolType.uint 128, Ratsol.Abi.SolType.address] contractYul " == 1
example : [Ratsol.Abi.SolType.uint 128, Ratsol.Abi.SolType.address] = [.uint 128, .address] := rfl

-- a parameter outside the subset leaves nothing to state
#guard occurrences { withInvariant with constructorParams := .error "string" } "contractDeploys" == 0

end RatsolTest.Verify.Source
