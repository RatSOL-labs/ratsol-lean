import RatsolTest.Diff.Case

/-!
# Differential cases: control flow

`switch` with and without `default`, `for` with `break` and `continue`, `if` on values other than
0 and 1, and the statements that end a call (`return`, `stop`, `revert`).
-/

namespace RatsolTest.Diff.ControlFlow

open RatsolTest.Diff

def cases : List DiffCase := [
  { name := "switchMatchNoDefault"
    code := <yul {
      switch 1
      case 1 { sstore(0, 1) }
      sstore(1, 2)
    } > },
  { name := "switchNoMatchNoDefault"
    code := <yul {
      switch 2
      case 1 { sstore(0, 1) }
      sstore(1, 2)
    } > },
  { name := "switchNoDefaultInLoop"
    code := <yul {
      let i := 0
      for {} lt(i, 3) { i := add(i, 1) }
      {
        switch i
        case 7 { sstore(1, 1) }
        sstore(0, add(sload(0), 1))
      }
    } > },
  { name := "switchMatchRevertingDefault"
    code := <yul {
      switch 1
      case 1 { sstore(0, 5) }
      default { revert(0, 0) }
    } > },
  { name := "switchNoMatchRunsDefault"
    code := <yul {
      switch 3
      case 1 { sstore(0, 5) }
      case 2 { sstore(0, 6) }
      default { sstore(0, 7) }
      sstore(1, 1)
    } > },
  { name := "switchOnlyDefault"
    code := <yul {
      switch calldatasize()
      default { sstore(0, 8) }
      sstore(1, 1)
    } > },
  { name := "forSum"
    code := <yul {
      let i := 0
      let s := 0
      for {} lt(i, 10) { i := add(i, 1) }
      {
        s := add(s, i)
      }
      sstore(0, s)
      sstore(1, i)
    } > },
  { name := "forBreakSkipsRest"
    code := <yul {
      let i := 0
      for {} 1 { i := add(i, 1) }
      {
        if eq(i, 3) { break }
        sstore(i, add(i, 10))
      }
      sstore(9, i)
    } > },
  { name := "forContinueSkipsRest"
    code := <yul {
      let i := 0
      for {} lt(i, 5) { i := add(i, 1) }
      {
        if mod(i, 2) { continue }
        sstore(add(i, 1), 1)
      }
      sstore(9, i)
    } > },
  { name := "nestedLoopsBreakInner"
    code := <yul {
      let i := 0
      let n := 0
      for {} lt(i, 3) { i := add(i, 1) }
      {
        let j := 0
        for {} 1 { j := add(j, 1) }
        {
          if eq(j, 2) { break }
          n := add(n, 1)
        }
        n := add(n, 10)
      }
      sstore(0, n)
    } > },
  { name := "ifTruthyValues"
    code := <yul {
      if 2 { sstore(0, 1) }
      if 0 { sstore(1, 1) }
      if not(0) { sstore(2, 1) }
    } > },
  { name := "returnEndsCall"
    code := <yul {
      sstore(0, 1)
      mstore(0, 42)
      return(0, 32)
      sstore(0, 2)
    } > },
  { name := "stopEndsCall"
    code := <yul {
      sstore(0, 1)
      stop()
      sstore(0, 2)
    } > },
  { name := "revertDiscardsWrites"
    code := <yul {
      sstore(0, 1)
      revert(0, 0)
    } >
    tx := { storage := [(0, 9)] } },
  { name := "invalidDiscardsWrites"
    code := <yul {
      sstore(0, 1)
      invalid()
    } >
    tx := { storage := [(0, 9)] } },
  { name := "emptyProgram"
    code := <yul { } > }
]

end RatsolTest.Diff.ControlFlow
