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
  ⟨"Vault", [⟨"balances", .mapping .address (.uint 256)⟩, ⟨"low", .uint 128⟩, ⟨"keeper", .address⟩,
    ⟨"frozen", .bool⟩], [("deposit()", 0xd0e30db0), ("balances(address)", 0x27e235e3)]⟩

#guard interfaceTerm sample ==
  "{ contract := \"Vault\", vars := [{ name := \"balances\", type := Ratsol.Abi.SolType.mapping \
  (Ratsol.Abi.SolType.address) (Ratsol.Abi.SolType.uint 256) }, { name := \"low\", type := \
  Ratsol.Abi.SolType.uint 128 }, { name := \"keeper\", type := Ratsol.Abi.SolType.address }, \
  { name := \"frozen\", type := Ratsol.Abi.SolType.bool }], selectors := [(\"deposit()\", \
  3504541104), (\"balances(address)\", 669136355)] }"

-- the printed text, pasted back
example : ({ contract := "Vault",
             vars := [{ name := "balances", type := Ratsol.Abi.SolType.mapping
                          (Ratsol.Abi.SolType.address) (Ratsol.Abi.SolType.uint 256) },
                      { name := "low", type := Ratsol.Abi.SolType.uint 128 },
                      { name := "keeper", type := Ratsol.Abi.SolType.address },
                      { name := "frozen", type := Ratsol.Abi.SolType.bool }],
             selectors := [("deposit()", 3504541104), ("balances(address)", 669136355)] } :
    Interface) = sample := rfl

-- a nested mapping, whose type `repr` would break over lines, stays on one line
def nested : Interface :=
  ⟨"N", [⟨"allowance", .mapping .address (.mapping .address (.uint 256))⟩], []⟩

#guard interfaceTerm nested ==
  "{ contract := \"N\", vars := [{ name := \"allowance\", type := Ratsol.Abi.SolType.mapping \
  (Ratsol.Abi.SolType.address) (Ratsol.Abi.SolType.mapping (Ratsol.Abi.SolType.address) \
  (Ratsol.Abi.SolType.uint 256)) }], selectors := [] }"

-- the printed text, pasted back exactly, on its one line
example : ({ contract := "N", vars := [{ name := "allowance", type := Ratsol.Abi.SolType.mapping (Ratsol.Abi.SolType.address) (Ratsol.Abi.SolType.mapping (Ratsol.Abi.SolType.address) (Ratsol.Abi.SolType.uint 256)) }], selectors := [] } :
    Interface) = nested := rfl

-- names that need escaping stay one string literal
#guard interfaceTerm ⟨"C\"x", [], [("f\\()", 1)]⟩ ==
  "{ contract := \"C\\\"x\", vars := [], selectors := [(\"f\\\\()\", 1)] }"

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

end RatsolTest.Verify.Source
