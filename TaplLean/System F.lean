import Lean

abbrev Name := String

inductive LType where
  | Bool
  | Var (name: Name)
  | Fn (T1: LType) (T2: LType)
  | Forall (name: Name) (T: LType)
deriving BEq, Ord, Repr

abbrev TCtx := List (Name × LType)
abbrev KCtx := List Name

inductive LTerm where
  | lit (b: Bool)
  | var (name: Name)
  | lam (x: Name) (T: LType) (t: LTerm)
  | app (f arg: LTerm)
  | tlam (X: Name) (t: LTerm)
  | tapp (f: LTerm) (T: LType)
deriving BEq, Ord, Repr

def isValue : LTerm → Bool
  | .lit _ => True
  | .lam _ _ _ => True
  | .tlam _ _ => True
  | _ => False

def FV : LTerm → Std.TreeSet Name
  | .lit _ => {}
  | .var x => {x}
  | .lam x _ t1 => .erase (FV t1) x
  | .app t1 t2 => .merge (FV t1) (FV t2)
  | .tlam _ t => FV t
  | .tapp f _ => FV f

partial def fresh (y: Name) (t: LTerm): Name :=
  -- append ' until the variable is fresh in t
  let y' := y ++ "'"
  if y' ∉ FV t then y' else fresh y' t

partial def subTermInTerm (x: Name) (s: LTerm) : LTerm → LTerm
  | .lit b => .lit b
  | .var y => if y = x then
      s
    else
      .var y
  | .lam y T t =>
    if y != x && y ∉ FV s then
      .lam y T (subTermInTerm x s t)
    else
      let y' := fresh y t
      subTermInTerm x s (.lam y' T (subTermInTerm y (.var y') t))
  | .app t1 t2 =>
    .app (subTermInTerm x s t1) (subTermInTerm x s t2)
  | .tlam X t => .tlam X (subTermInTerm x s t)
  | .tapp t T => .tapp (subTermInTerm x s t) T


partial def subTypeInTerm (x: Name) (S: LType): LTerm -> LTerm := sorry

def eval : LTerm → LTerm
  -- E-AppAbs
  | .app (.lam x _ t12) v2 =>
    subTermInTerm x v2 t12
  | .app t1 t2 =>
    if isValue t1 then
      -- E-App2
      let t2' := (eval t2)
      .app t1 t2'
    else
      -- E-App1
      let t1' := (eval t1)
      .app t1' t2
  | .tapp (.tlam X t12) T2 =>
    subTypeInTerm X T2 t12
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
        if (T11 != T11') then
          none
        else
          some (T12)
      | _ => none

open Lean Elab Meta PrettyPrinter Delaborator

declare_syntax_cat ul_type
syntax "Bool"                   : ul_type
syntax ul_type " -> " ul_type   : ul_type
syntax "(" ul_type ")"          : ul_type

syntax "[ul_type|" ul_type "]"  : term

macro_rules
  | `([ul_type| Bool ]) => `(LType.Bool)
  | `([ul_type| $T1:ul_type -> $T2:ul_type ]) =>
    `(LType.Fn [ul_type| $T1] [ul_type| $T2])
  | `([ul_type| ($T:ul_type)]) => `([ul_type| $T])

@[app_unexpander LType.Bool]
def unexpandBool : Unexpander
  | _ => `([ul_type| Bool ])

@[app_unexpander LType.Fn]
def unexpandFn : Unexpander
  | `($_fn [ul_type| $T1:ul_type] [ul_type| $T2:ul_type]) =>
    `([ul_type| $T1 -> $T2 ])
  | _ => throw ()

declare_syntax_cat ul_term
syntax ident                              : ul_term
syntax "λ" ident ":" ul_type "." ul_term  : ul_term
syntax:50 ul_term:50 ul_term:51           : ul_term
syntax "true"                             : ul_term
syntax "false"                            : ul_term
syntax "(" ul_term ")"                    : ul_term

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

#eval typeOf [] [ul_term| (λ x : Bool . x)]
#eval typeOf [] [ul_term| (λ x : Bool . x) true]

#check [ul_term| (λ x : Bool -> Bool . x) (λ y : Bool . y)]
#eval typeOf [] [ul_term| (λ x : Bool -> Bool . x) (λ y : Bool . y)]
