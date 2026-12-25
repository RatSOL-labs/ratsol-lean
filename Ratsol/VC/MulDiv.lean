import Ratsol.VC.Library
import Ratsol.Yul.MulDivConstant

/-!
# Calls of `mulDiv` in symbolic execution

`mulDivFacts` finds the functions of a contract that have a definition `Ratsol.Yul.MulDiv` or
`Ratsol.Yul.MulDivConstant` covers, and `mulDivCall`, a simproc of `vc_simp`, rewrites a call of one
to its result: two `if`s, on the divisor and on the size of the quotient, that `vc_loop` splits on. How
this works, and what is trusted, is described in `Ratsol.VC.Library`.

Which operands `solc` replaced by constants is read off the definition (`mulDivForm?`), and the
definition of that form is then compared with it.
-/

namespace Ratsol.VC

open Lean Meta Ratsol.Yul.MulDiv
open EvmYul.Yul.Ast (YulContract Stmt)

/-- The form of a `mulDiv` that `HasMulDiv` covers. -/
inductive MulDivForm where
  /-- The divisor is an argument, with the check for zero inlined or in a helper. -/
  | general (fs : Factors) (shift : Option Nat) (helper : Option String)
  /-- The divisor is a constant. -/
  | constant (fs : Factors) (shift : Option Nat) (d : Divisor)
  deriving BEq, Repr, ToExpr

/-- `e` as a constant, if it is written in one of the ways of `Constant`. -/
def constant? : EvmYul.Yul.Ast.Expr → Option Constant
  | .Lit n => some (.lit n.toNat)
  | .Call (.inl .NOT) [.Lit n] => some (.not n.toNat)
  | .Call (.inl .SHL) [.Lit k, .Lit n] => some (.shl k.toNat n.toNat)
  | .Call (.inl .NOT) [.Call (.inl .SHL) [.Lit k, .Lit n]] => some (.notShl k.toNat n.toNat)
  | .Call (.inl .SUB) [.Call (.inl .SHL) [.Lit k, .Lit n], .Lit m] =>
    some (.shlSub k.toNat n.toNat m.toNat)
  | _ => none

/-- The factors and the shift of a body: from what it sets `usr$mm` and `var_low` to. -/
def factors? (body : List Stmt) : Option (Factors × Option Nat) := do
  let fs ← body.findSome? fun
    | .Let ["usr$mm"] (some (.Call (.inl .MULMOD) [x, y, _])) =>
      match constant? x, constant? y with
      | none, none => some Factors.params
      | some c, none => some (.constantX c)
      | none, some c => some (.constantY c)
      | _, _ => none
    | _ => none
  let shift ← body.findSome? fun
    | .Let ["var_low"] (some (.Call (.inl .SHL) [.Lit k, _])) => some (some k.toNat)
    | .Let ["var_low"] _ => some none
    | _ => none
  return (fs, shift)

/-- The constant divisor of a body: from the check that the quotient fits, and the factor of the last
    product, which is the inverse of its odd part. -/
def divisor? (body : List Stmt) : Option Divisor := do
  let d ← body.findSome? fun
    | .If (.Call (.inl .ISZERO) [.Call (.inl .GT) [d, _]]) _ => constant? d
    | _ => none
  let v := d.word.toNat
  guard (v != 0)
  let k := (List.range 256).countP fun i => v % 2 ^ (i + 1) == 0
  if v == 2 ^ k then return .power d k
  let .Let _ (some (.Call (.inl .MUL) [_, i])) ← body.getLast? | none
  let i ← constant? i
  return if k = 0 then .odd d i else .even d k i

/-- How the function `f` of `c` is a `mulDiv` that `HasMulDiv` covers, if it is. A helper for the
    division is one of `names`. -/
def mulDivForm? (c : YulContract) (names : List String) (f : String) : Option MulDivForm := do
  let d ← c.functions.lookup f
  let (fs, shift) ← factors? d.body
  guard (fs.validShift shift)
  if let some v := divisor? d.body then
    guard (v.valid && d == mulDivConstantDef fs shift v)
    return .constant fs shift v
  if d == mulDivDef fs shift divideInline then return .general fs shift none
  let h ← names.find? fun h =>
    d == mulDivDef fs shift (divideByCall h) && c.functions.lookup h == some wrappingDivDef
  return .general fs shift (some h)

/-- The functions of `c` among `names` that are a `mulDiv` `HasMulDiv` covers. -/
def mulDivForms (c : YulContract) (names : List String) : List (String × MulDivForm) :=
  names.filterMap fun f => (mulDivForm? c names f).map (f, ·)

private unsafe def evalMulDivFormsImpl (e : Expr) : MetaM (List (String × MulDivForm)) :=
  evalExpr (List (String × MulDivForm)) (toTypeExpr (List (String × MulDivForm))) e

/-- The value of `e`, computed by the compiled code. -/
@[implemented_by evalMulDivFormsImpl]
private opaque evalMulDivForms (e : Expr) : MetaM (List (String × MulDivForm))

/-- `HasMulDiv x y d c f` with its proof, for each function `f` of the contract constant `c` that has a
    definition it covers. `names` are the string literals of `c`'s function table. Nothing is
    evaluated for a table without the variable name `usr$mm`. -/
def mulDivFacts (c : Expr) (names : List String) : MetaM (List (Expr × Expr)) := do
  unless names.contains "usr$mm" do return []
  -- a contract that is not compiled cannot be evaluated: its calls are run
  let forms ← try evalMulDivForms (mkApp2 (mkConst ``mulDivForms) c (toExpr names))
    catch _ => return []
  forms.mapM fun (f, form) => do
    let ty (fs : Factors) (d : Option Nat) := mkAppN (mkConst ``HasMulDiv)
      #[toExpr fs.constantX?, toExpr fs.constantY?, toExpr d, c, toExpr f]
    match form with
    | .general fs shift none =>
      provedByTable (ty fs none) ``HasMulDiv.inline #[c, toExpr f, toExpr fs, toExpr shift] 2
    | .general fs shift (some h) =>
      provedByTable (ty fs none) ``HasMulDiv.byCall
        #[c, toExpr f, toExpr fs, toExpr shift, toExpr h] 3
    | .constant fs shift d =>
      provedByTable (ty fs d.value) ``HasMulDiv.constant
        #[c, toExpr f, toExpr fs, toExpr shift, toExpr d] 3

/-- `Arguments ops args`, for the operands `ops`, constants or not, and the proofs `values` of
    `w.toNat = v` for the arguments. -/
def mkArguments : List (Option Nat) → List Expr → MetaM Expr
  | [], _ => return mkConst ``Arguments.nil
  | some v :: ops, values => do
    mkAppM ``Arguments.constant #[mkNatLit v, ← mkArguments ops values]
  | none :: ops, h :: values => do
    let some (_, lhs, _) := (← inferType h).eq? | throwError "mkArguments: not an equation"
    mkAppM ``Arguments.argument #[lhs.appArg!, h, ← mkArguments ops values]
  | none :: _, [] => throwError "mkArguments: an argument is missing"

/-- The operands of a fact `HasMulDiv x y d c f` that are constants. -/
def mulDivOperands (ty : Expr) : MetaM (List (Option Nat)) :=
  (ty.getAppArgs.extract 0 3).toList.mapM fun e => do
    let_expr Option.some _ v := e | return none
    let some v ← getNatValue? v | throwError "mulDivOperands: not a literal"
    return some v

/-- A call of a function `f` with a hypothesis `HasMulDiv x y d c f`: its result, by
    `HasMulDiv.call_eq`. -/
simproc_decl mulDivCall (EvmYul.Yul.call _ _ _ _ _) :=
  rewriteCall ``HasMulDiv (fun ty => return (← mulDivOperands ty).countP (·.isNone)) fun p => do
    let args ← mkArguments (← mulDivOperands (← inferType p.has)) p.values.toList
    mkAppOptM ``HasMulDiv.call_eq #[p.shared, p.store, p.co, none, none, none, none, none, p.has,
      p.fuel, p.hfuel, none, none, none, none, args]

end Ratsol.VC
