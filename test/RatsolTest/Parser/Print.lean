import Ratsol.Yul.Print

/-!
# Printer tests
-/

namespace RatsolTest.Parser.Print

open Ratsol.Yul.Cst Ratsol.Yul.Print

def num (t : String) : Expr := .lit (.number t)

example : printBlock [] = "{ }\n" := by decide +kernel +kernel

example : printBlock
    [.letDecl ["x", "y"] (some (.call "f" [num "0x20", .lit (.string "a\\\"b")])), .letDecl ["z"] none,
     .assign ["x"] (.lit (.bool true)),
     .ifStmt (.var "x") [.exprStmt (.call "revert" [num "0", num "0"])],
     .switchStmt (.var "y") [(.number "1", []), (.hex "ff", [.breakStmt])] (some [.leaveStmt]),
     .forLoop [] (num "1") [] [.continueStmt],
     .funDef "f" ["a", "b"] ["r"] [.block []]] =
  "{
    let x, y := f(0x20, \"a\\\"b\")
    let z
    x := true
    if x {
        revert(0, 0)
    }
    switch y
    case 1 { }
    case hex\"ff\" {
        break
    }
    default {
        leave
    }
    for { } 1 { } {
        continue
    }
    function f(a, b) -> r {
        { }
    }
}
" := by decide +kernel

example : printObject (.mk "C" [.block []]
      [.inl (.mk "C_deployed" [.exprStmt (.call "stop" [])] [.inr ⟨".metadata", .hex "a1"⟩])]) =
  "object \"C\" {
    code {
        { }
    }
    object \"C_deployed\" {
        code {
            stop()
        }
        data \".metadata\" hex\"a1\"
    }
}
" := by decide +kernel

end RatsolTest.Parser.Print
