import Ratsol.Abi.Selector

/-!
# Function signatures

Checked by the Lean kernel (`decide`). The selectors themselves need the native keccak256, so they are
checked against `solc`'s output by `lake exe crossCheck` instead.
-/

namespace RatsolTest.Abi.Selector

open Ratsol.Abi SolType

example : signature "include" [uint 128] = "include(uint128)" := by decide
example : signature "transfer" [address, uint 256] = "transfer(address,uint256)" := by decide
example : signature "deposit" [] = "deposit()" := by decide

-- Getters: none for a value type, one per key for a mapping.
example : signature "total" (getterParams (uint 256)) = "total()" := by decide
example : signature "balanceOf" (getterParams (mapping address (uint 256)))
    = "balanceOf(address)" := by decide
example : signature "allowance" (getterParams (mapping address (mapping address (uint 256))))
    = "allowance(address,address)" := by decide

end RatsolTest.Abi.Selector
