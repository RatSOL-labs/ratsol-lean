import Ratsol.VC.Loop

/-!
# `switch` on a value that is not known

`exec_switch` states a `switch` as one `if` per case, in the order of the cases, so that `vc_loop`
splits on a value it does not know and takes the case it does.
-/

namespace RatsolTest.VC

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.VC

/-- Two cases and a default that end differently. -/
def cases : List (UInt256 × List Stmt) :=
  [(.ofNat 1, [.Leave]), (.ofNat 2, [.Break])]

-- an unknown value: one `if` per case, then the default
example (s : Yul.State) (v : UInt256) :
    exec 10 (.Switch (.Lit v) cases [.Continue]) none s
      = if v = .ofNat 1 then exec 9 (.Block [.Leave]) none s
        else if v = .ofNat 2 then exec 9 (.Block [.Break]) none s
        else exec 9 (.Block [.Continue]) none s := by
  rw [exec_switch, eval]
  rfl

-- a known value: its case only
example (s : Yul.State) :
    exec 10 (.Switch (.Lit (.ofNat 2)) cases [.Continue]) none s
      = exec 9 (.Block [.Break]) none s := by
  rw [exec_switch, eval]
  rfl

end RatsolTest.VC
