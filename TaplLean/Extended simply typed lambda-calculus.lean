import Lean

abbrev Name := String

inductive LType where
  | Bool
  | Fn (T1: LType) (T2: LType)
  -- Extensions
  | Unit
  | Prod (T1: LType) (T2: LType)
  | Tuple (Ts: List LType)
deriving BEq, Ord, Repr, Inhabited

abbrev Ctx := List (Name × LType)

inductive LTerm where
  | lit (b: Bool)
  | var (name: Name)
  | lam (x: Name) (T: LType) (body: LTerm)
  | app (f arg: LTerm)
  -- Extensions
  | unit
  | as (t: LTerm) (T: LType)
  | lt (x: Name) (init: LTerm) (body: LTerm)
  | pair (l: LTerm) (r: LTerm)
  | fst (t: LTerm)
  | snd (t: LTerm)
  | tuple (ts: List LTerm)
  | proj (t: LTerm) (i: Nat)
deriving BEq, Ord, Repr, Inhabited

def isValue : LTerm → Bool
  | .lit _ => True
  | .lam _ _ _ => True
  | _ => False

def FV : LTerm → Std.TreeSet Name
  | .lit _ => {}
  | .var x => {x}
  | .lam x _ t1 => .erase (FV t1) x
  | .app t1 t2 => .merge (FV t1) (FV t2)
  -- Extensions
  | .unit => {}
  | .as t _ => FV t
  | .lt x i b => .erase (.merge (FV i) (FV b)) x
  | .pair l r => .merge (FV l) (FV r)
  | .fst t => FV t
  | .snd t => FV t
  | .tuple ts => List.foldl (fun acc t => .merge acc (FV t)) {} ts
  | .proj t _ => FV t

partial def fresh (y: Name) (t: LTerm): Name :=
  -- append ' until the variable is fresh in t
  let y' := y ++ "'"
  if y' ∉ FV t then y' else fresh y' t

partial def sub (x: Name) (s: LTerm) : LTerm → LTerm
  | .lit b => .lit b
  | .var y => if y = x then s else .var y
  | .lam y T t1 =>
    if y != x && y ∉ FV s then
      .lam y T (sub x s t1)
    else
      let y' := fresh y t1
      sub x s (.lam y' T (sub y (.var y') t1))
  | .app t1 t2 => .app (sub x s t1) (sub x s t2)
  -- Extension
  | .unit => .unit
  | .as t T => .as (sub x s t) T
  | .lt y i b =>
    let i := (sub x s i)
    if y != x && y ∉ FV s then
      .lt y i (sub x s b)
    else
      let y' := fresh y b
      sub x s (.lt y' i (sub y (.var y') b))
  | .pair l r => .pair (sub x s l) (sub x s r)
  | .fst t => .fst (sub x s t)
  | .snd t => .snd (sub x s t)
  | .tuple ts => .tuple (List.map (fun t => sub x s t) ts)
  | .proj t i => .proj (sub x s t) i

partial def eval : LTerm → LTerm
  -- E-AppAbs
  | .app (.lam x _ t12) v2 =>
    sub x v2 t12
  | .app t1 t2 =>
    if isValue t1 then
      -- E-App2
      let t2' := eval t2
      .app t1 t2'
    else
      -- E-App1
      let t1' := eval t1
      .app t1' t2
  -- Extensions
  | .as t1 T =>
    if isValue t1 then
      -- E-Ascribe
      eval t1
    else
      -- E-Ascribe1
      let t1' := eval t1
      eval (.as t1' T)
  | .lt x t1 t2 =>
    if isValue t1 then
      -- E-LetV
      sub x t1 t2
    else
      -- E-Let
      let t1' := eval t1
      .lt x t1' t2
  | .pair t1 t2 =>
    if isValue t1 then
      -- E-Pair2
      let t2' := eval t2
      .pair t1 t2'
    else
      -- E-Pair1
      let t1' := eval t1
      .pair t1' t2
  | .fst p@(.pair t1 t2) =>
      if isValue t1 && isValue t2 then
        -- E-PairBeta1
        t1
      else
        -- E-Proj1
        .fst (eval p)
  | .snd p@(.pair t1 t2) =>
      if isValue t1 && isValue t2 then
        -- E-PairBeta2
        t2
      else
        -- E-Proj2
        .snd (eval p)
  | .proj t1@(.tuple ts) i =>
    if ts.all isValue then
      -- E-ProjTuple
      ts[i]!
    else
      -- E-Proj
      .proj (eval t1) i
  | .tuple ts =>
    -- E-Tuple
    .tuple (List.map eval ts)

  | t => t

def lookup (x: Name) (Γ: Ctx): Option LType :=
  match Γ with
    | [] => none
    | (y, T) :: Γ => if y = x then some T else lookup x Γ
infix:90 " ∈ " => lookup

def typeOf (Γ: Ctx) : LTerm -> Option LType
  -- T-BoolLit
  | .lit _ => some .Bool
  -- T-Var
  | .var x => do
    let T ← x ∈ Γ
    some T
  -- T-Abs
  | .lam x T1 t2 => do
    let T2 ← typeOf ((x, T1) :: Γ) t2
    some (.Fn T1 T2)
  -- T-App
  | .app t1 t2 => do
    let F ← typeOf Γ t1
    match F with
      | .Fn T11 T12 => do
        let T11' ← typeOf Γ t2
        if (T11 != T11') then none else some T12
      | _ => none
  -- Extensions
  -- T-Unit
  | .unit => some .Unit
  -- T-Ascribe
  | .as t1 T => do
    let T' ← typeOf Γ t1
    if (T != T') then none else some T
  -- T-Let
  | .lt x t1 t2 => do
    let T1 ← typeOf Γ t1
    let T2 ← typeOf ((x, T1) :: Γ) t2
    some T2
  -- T-Pair
  | .pair t1 t2 => do
    let T1 ← typeOf Γ t1
    let T2 ← typeOf Γ t2
    some (.Prod T1 T2)
  -- T-Proj1
  | .fst t1 => do
    let T ← typeOf Γ t1
    match T with
      | .Prod T11 _ =>
        some T11
      | _ => none
  -- T-Proj2
  | .snd t1 => do
    let T ← typeOf Γ t1
    match T with
      | .Prod _ T12 =>
        some T12
      | _ => none
  -- T-Tuple
  | .tuple ts => do
    let Ts ← List.mapM (typeOf Γ) ts
    some (.Tuple Ts)
  -- T-Proj
  | .proj t1 j => do
    let T ← typeOf Γ t1
    match T with
      | .Tuple Ts => Ts[j]!
      | _ => none


open Lean Elab Meta PrettyPrinter Delaborator

declare_syntax_cat ul_type
syntax "Bool"                         : ul_type
syntax ul_type " -> " ul_type         : ul_type
syntax "(" ul_type ")"                : ul_type
-- Extensions
syntax "Unit"                         : ul_type
syntax ul_type " × " ul_type          : ul_type
-- Add Tuple Type

syntax "[ul_type|" ul_type "]"  : term

macro_rules
  | `([ul_type| Bool ]) => `(LType.Bool)
  | `([ul_type| $T1:ul_type -> $T2:ul_type ]) =>
    `(LType.Fn [ul_type| $T1] [ul_type| $T2])
  | `([ul_type| ($T:ul_type)]) => `([ul_type| $T])
  -- Extensions
  | `([ul_type| Unit ]) => `(LType.Unit)
  | `([ul_type| $T1:ul_type × $T2:ul_type]) =>
    `(.Prod [ul_type| $T1] [ul_type| $T2])

@[app_unexpander LType.Bool]
def unexpandBool : Unexpander
  | _ => `([ul_type| Bool ])

@[app_unexpander LType.Fn]
def unexpandFn : Unexpander
  | `($_fn [ul_type| $T1:ul_type] [ul_type| $T2:ul_type]) =>
    `([ul_type| $T1 -> $T2 ])
  | _ => throw ()

-- Extensions
@[app_unexpander LType.Unit]
def unexpandUnitT : Unexpander
  | _ => `([ul_type| Unit ])

@[app_unexpander LType.Prod]
def unexpandProd : Unexpander
  | `($_prod [ul_type| $T1:ul_type] [ul_type| $T2:ul_type]) =>
    `([ul_type| $T1 × $T2 ])
  | _ => throw ()

declare_syntax_cat ul_term
syntax ident                                : ul_term
syntax "λ" ident ":" ul_type "." ul_term    : ul_term
syntax:50 ul_term:50 ul_term:51             : ul_term
syntax "true"                               : ul_term
syntax "false"                              : ul_term
syntax "(" ul_term ")"                      : ul_term
-- Extensions
syntax "unit"                               : ul_term
syntax ul_term " as " ul_type               : ul_term
syntax "let" ident "=" ul_term "in" ul_term : ul_term
syntax "{" ul_term "," ul_term "}"          : ul_term
syntax ul_term ".1"                         : ul_term
syntax ul_term ".2"                         : ul_term
-- Add Tuple and Projection

syntax "[ul_term|" ul_term "]"            : term

macro_rules
  | `([ul_term| $x:ident ]) =>
    `(LTerm.var $(Lean.quote (toString x.getId)))
  | `([ul_term| λ $x:ident : $T:ul_type . $t:ul_term ]) =>
    `(LTerm.lam $(Lean.quote (toString x.getId)) [ul_type| $T] [ul_term| $t])
  | `([ul_term| $t1:ul_term $t2:ul_term]) =>
    `(LTerm.app [ul_term| $t1] [ul_term| $t2])
  | `([ul_term| true]) => `(LTerm.lit True)
  | `([ul_term| false]) => `(LTerm.lit False)
  | `([ul_term| ($t:ul_term)]) => `([ul_term| $t])
  -- Extensions
  | `([ul_term| unit]) => `(LTerm.unit)
  | `([ul_term| $t:ul_term as $T:ul_type ]) =>
    `(LTerm.as [ul_term| $t] [ul_type| $T])
  | `([ul_term| let $x:ident = $i:ul_term in $b:ul_term]) =>
    `(LTerm.lt $(Lean.quote (toString x.getId)) [ul_term| $i] [ul_term| $b])
  | `([ul_term| { $l:ul_term, $r:ul_term } ]) =>
    `(LTerm.pair [ul_term| $l] [ul_term| $r])
  | `([ul_term| $t:ul_term.1]) =>
    `(LTerm.fst [ul_term| $t])
  | `([ul_term| $t:ul_term.2]) =>
    `(LTerm.snd [ul_term| $t])

@[app_unexpander LTerm.lit]
def unexpandLit : Unexpander
  | `($_lit True) => `([ul_term| true])
  | `($_lit False) => `([ul_term| false])
  | _ => throw ()

@[app_unexpander LTerm.var]
def unexpandVar : Unexpander
  | `($_var $x:str) =>
    let str := x.getString
    let name := mkIdent $ Name.mkSimple str
    `([ul_term| $(⟨name.raw⟩)])
  | _ => throw ()

@[app_unexpander LTerm.lam]
def unexpandLam : Unexpander
  | `($_lam $x:str [ul_type| $T:ul_type] [ul_term| $t:ul_term ]) =>
    let str := x.getString
    let name := mkIdent $ Name.mkSimple str
    `([ul_term| λ $name : $T . $t])
  | _ => throw ()

@[app_unexpander LTerm.app]
def unexpandApp : Unexpander
  | `($_app [ul_term| $f:ul_term] [ul_term| $arg:ul_term]) =>
    `([ul_term| ($f) ($arg)])
  | _ => throw ()

-- Extensions
@[app_unexpander LTerm.unit]
def unexpandUnitTerm : Unexpander
  | _ => `([ul_term| unit])

@[app_unexpander LTerm.as]
def unexpandAs : Unexpander
  | `($_as [ul_term| $t:ul_term] [ul_type| $T:ul_type]) =>
    `([ul_term| $t as $T ])
  | _ => throw ()

@[app_unexpander LTerm.lt]
def unexpandLt : Unexpander
  | `($_lt $x:str [ul_term| $i:ul_term] [ul_term| $b:ul_term]) =>
    let str := x.getString
    let name := mkIdent $ Name.mkSimple str
    `([ul_term| let $name = $i in $b ])
  | _ => throw ()

@[app_unexpander LTerm.pair]
def unexpandPair : Unexpander
  | `($_pair [ul_term| $l:ul_term] [ul_term| $r:ul_term]) =>
    `([ul_term| {$l, $r} ])
  | _ => throw ()

@[app_unexpander LTerm.fst]
def unexpandFst : Unexpander
  | `($_fst [ul_term| $t:ul_term]) =>
    `([ul_term| $t.1 ])
  | _ => throw ()

@[app_unexpander LTerm.snd]
def unexpandSnd : Unexpander
  | `($_snd [ul_term| $t:ul_term]) =>
    `([ul_term| $t.2 ])
  | _ => throw ()

#eval typeOf [] [ul_term| (λ x : Bool . x)]
#eval typeOf [] [ul_term| (λ x : Bool . x) true]

#eval typeOf [] [ul_term| ((λ x : Bool × Bool . x) {true, false}).1]
