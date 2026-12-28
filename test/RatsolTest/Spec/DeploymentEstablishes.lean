import Ratsol.Axioms
import Ratsol.Spec.Deployment
import Ratsol.Tactic.KernelRfl
import Ratsol.VC.Meets
import Ratsol.VC.Prove
import Ratsol.Yul.DeployExec
import Ratsol.Yul.Elab

/-!
# What `DeploymentEstablishes` accepts and rejects

Small hand-written objects in the shape of `solc`'s output, for a contract with one state variable
`t` and the invariant `t == 5`:

- `storesFive` rejects a value and stores 5: the statement holds, for any caller and value;
- `loops` never ends, so every deployment runs out of fuel: `Establishes` holds of it, because no
  deployment ends with a storage, and `DeploymentEstablishes` does not, also when the parameters'
  types are given as ones no argument has;
- `storesFour` ends with 4 in `t`: the statement fails;
- bytecode that does not hold the runtime object at its end: the statement fails.
-/

namespace RatsolTest.Spec.DeploymentEstablishes

open EvmYul EvmYul.Yul Ratsol.Yul Ratsol.Spec

def iface : Interface :=
  { contract := "C", vars := [⟨"t", .uint 256⟩],
    selectors := [("f()", 7)], unselected := [] }

def text : String := "spec C { invariant t == 5; function f() { } }"

/-- The output for a contract with the creation code `code`. The bytes only have to hold the runtime
object at their end: this creation code does not read them. -/
def object (code : String) : String :=
  "object \"C\" { code { " ++ code ++ " } object \"C_deployed\" { code { } } }"

def creation : ByteArray := ⟨#[1, 2, 3]⟩

theorem creation_size : creation.size = 3 := by kernel_rfl

def runtime : ByteArray := ⟨#[3]⟩

def objects : List DataObject :=
  [⟨.ofNat (0x43 * 2 ^ 248), .ofNat 0, .ofNat 3⟩,
   ⟨.ofNat (0x435f6465706c6f796564 * 2 ^ 176), .ofNat 2, .ofNat 1⟩]

/-- The deployment of the creation code `code` on these bytes. -/
def deploy (code : Ast.YulContract) (caller : AccountAddress) (value : UInt256) (args : List Nat) :
    Outcome :=
  callDispatcher 100 .none (deployStateWith code (creation ++ abiWords args) objects caller value)

/-! ## A deployment that establishes the invariant -/

def storesFive : String := object "if callvalue() { revert(0, 0) } sstore(0, 5)"

def storesFiveCode : Ast.YulContract := yul_creation% storesFive

theorem storesFive_deployment :
    deployment storesFive creation runtime = .ok (deploy storesFiveCode) :=
  deployment_eq (by kernel_rfl) (by kernel_rfl)

theorem storesFive_reverts (caller : AccountAddress) (value : UInt256) (hv : value ≠ .ofNat 0) :
    callReverted (deploy storesFiveCode caller value []) = true := by
  simp only [deploy, deployStateWith]
  vc_prove

theorem storesFive_slot (caller : AccountAddress) :
    slotAfter (.ofNat 0) (deploy storesFiveCode caller ⟨0⟩ []) = some (.ofNat 5) := by
  simp only [slotAfter, storageAfter, deploy, deployStateWith]
  rw [storesFiveCode.eq_def]
  deploy_exec [creation_size]
  exact Account.getD_find?_updateStorage _ _ _

theorem storesFive_establishes :
    DeploymentEstablishes iface [] storesFive creation runtime text := by
  rw [deploymentEstablishes_iff storesFive_deployment]
  refine ⟨by decide, ?_, ?_⟩
  · intro caller value
    by_cases hv : value = .ofNat 0
    · subst hv
      obtain ⟨σ, hσ, _⟩ := storageAfter_of_slotAfter (storesFive_slot caller)
      exact .inr ⟨σ, hσ⟩
    · exact .inl (storesFive_reverts caller value hv)
  · establishes_goal
    intro caller value σ hσ
    by_cases hv : value = .ofNat 0
    · subst hv
      rw [slotWord_of_slotAfter hσ (storesFive_slot caller)]
      rfl
    · have h := storesFive_reverts caller value hv
      rw [callReverted_of_storageAfter hσ] at h
      exact absurd h Bool.false_ne_true

#assert_proved storesFive_establishes

/-! ## A deployment that runs out of fuel -/

def loops : String := object "for { } 1 { } { }"

def loopsCode : Ast.YulContract := yul_creation% loops

theorem loops_deployment : deployment loops creation runtime = .ok (deploy loopsCode) :=
  deployment_eq (by kernel_rfl) (by kernel_rfl)

/-- Whether an outcome is running out of fuel. -/
def outOfFuel : Outcome → Bool
  | .error .OutOfFuel => true
  | _ => false

theorem loops_outOfFuel (caller : AccountAddress) (value : UInt256) :
    outOfFuel (deploy loopsCode caller value []) = true := by
  simp only [outOfFuel, deploy, deployStateWith]
  rw [loopsCode.eq_def]
  deploy_exec [creation_size, EvmYul.Yul.loop]

theorem storageAfter_of_outOfFuel {r : Outcome} (h : outOfFuel r = true) : storageAfter r = none := by
  unfold outOfFuel at h
  split at h
  · rfl
  · exact absurd h Bool.false_ne_true

theorem callReverted_of_outOfFuel {r : Outcome} (h : outOfFuel r = true) : callReverted r = false := by
  unfold outOfFuel at h
  split at h
  · rfl
  · exact absurd h Bool.false_ne_true

/-- `Establishes` alone accepts it. -/
theorem loops_establishes : Establishes iface [] (deploy loopsCode) text := by
  establishes_goal
  intro caller value σ hσ
  rw [storageAfter_of_outOfFuel (loops_outOfFuel caller value)] at hσ
  exact absurd hσ (by simp)

#assert_proved loops_establishes

theorem loops_fails : ¬ DeploymentEstablishes iface [] loops creation runtime text := by
  rw [deploymentEstablishes_iff loops_deployment]
  rintro ⟨-, h, -⟩
  have hf : outOfFuel (deploy loopsCode contractAddr ⟨0⟩ (Ratsol.Abi.encodeArgs [] [])) = true :=
    loops_outOfFuel contractAddr ⟨0⟩
  rcases h contractAddr ⟨0⟩ with h | ⟨σ, h⟩
  · rw [callReverted_of_outOfFuel hf] at h
    exact Bool.false_ne_true h
  · rw [storageAfter_of_outOfFuel hf] at h
    exact absurd h (by simp)

#assert_proved loops_fails

/-- With a mapping as a parameter's type there is no argument to deploy with, so what is said of
every argument holds even here; the statement still fails. -/
theorem loops_mapping_endsOrReverts :
    EndsOrReverts [.mapping .address .bool] (deploy loopsCode) :=
  fun _ _ x hx => absurd hx (Nat.not_lt_zero x)

theorem loops_mapping_fails :
    ¬ DeploymentEstablishes iface [.mapping .address .bool] loops creation runtime text := by
  rw [deploymentEstablishes_iff loops_deployment]
  rintro ⟨h, -⟩
  exact (h _ (List.mem_singleton.mpr rfl)).1

#assert_proved loops_mapping_fails

-- The types the examples' constructors take are accepted.
example : ∀ t ∈ [Ratsol.Abi.SolType.uint 256, .uint 128, .fixedBytes 4, .address,
    .bool], t.IsValue ∧ t.WellFormed := by
  decide

/-! ## A deployment that breaks the invariant -/

def storesFour : String := object "sstore(0, 4)"

def storesFourCode : Ast.YulContract := yul_creation% storesFour

theorem storesFour_deployment :
    deployment storesFour creation runtime = .ok (deploy storesFourCode) :=
  deployment_eq (by kernel_rfl) (by kernel_rfl)

/-- What `Establishes` says here, written out. -/
theorem invariant_of_establishes {deploy : AccountAddress → UInt256 → List Nat → Outcome}
    (h : Establishes iface [] deploy text) (caller : AccountAddress) (value : UInt256) (σ : Storage)
    (hσ : storageAfter (deploy caller value []) = some σ) : (slotWord σ (.ofNat 0) : Int) = 5 := by
  have hc : (checkText iface text).map (·.initStatement [] deploy) = .ok
      (∀ (caller : AccountAddress) (value : UInt256) (σ : Storage),
        storageAfter (deploy caller value []) = some σ → (slotWord σ (.ofNat 0) : Int) = 5) := by
    kernel_rfl
  unfold Establishes at h
  split at h
  · next c hk =>
    rw [hk] at hc
    exact Eq.mp (Except.ok.inj hc) h caller value σ hσ
  · exact h.elim

theorem storesFour_slot (caller : AccountAddress) :
    slotAfter (.ofNat 0) (deploy storesFourCode caller ⟨0⟩ []) = some (.ofNat 4) := by
  simp only [slotAfter, storageAfter, deploy, deployStateWith]
  rw [storesFourCode.eq_def]
  deploy_exec [creation_size]
  exact Account.getD_find?_updateStorage _ _ _

theorem storesFour_fails : ¬ DeploymentEstablishes iface [] storesFour creation runtime text := by
  rw [deploymentEstablishes_iff storesFour_deployment]
  rintro ⟨-, -, h⟩
  obtain ⟨σ, hσ, h4⟩ := storageAfter_of_slotAfter (storesFour_slot contractAddr)
  have h5 := invariant_of_establishes h contractAddr ⟨0⟩ σ hσ
  rw [slotWord, h4] at h5
  exact absurd h5 (by decide)

#assert_proved storesFour_fails

/-! ## Output that gives no deployment -/

theorem wrongRuntime_fails :
    ¬ DeploymentEstablishes iface [] storesFive creation ⟨#[1]⟩ text :=
  not_deploymentEstablishes_of_error
    (e := "the runtime bytecode is not at the end of the creation bytecode") fun _ => by kernel_rfl

#assert_proved wrongRuntime_fails

end RatsolTest.Spec.DeploymentEstablishes
