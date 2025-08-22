import Lean

abbrev Name := String

inductive LTerm where
  | var (name: Name)
  | lam (x: Name) (t: LTerm)
  | app (f arg: LTerm)
deriving BEq, Ord, Repr

def isValue : LTerm → Bool
  | .lam _ _ => True
  | _ => False

def FV : LTerm → Std.TreeSet Name
  | .var x => {x}
  | .lam x t1 => .erase (FV t1) x
  | .app t1 t2 => .merge (FV t1) (FV t2)

partial def fresh (y: Name) (t: LTerm): Name :=
  -- append ' until the variable is fresh in t
  let y' := y ++ "'"
  if y' ∉ FV t then y' else fresh y' t

partial def sub (x: Name) (s: LTerm) : LTerm → LTerm
  | .var y => if y = x then
      s                             -- case 1
    else
      .var y                        -- case 2
  | .lam y t1 =>
    if y != x && y ∉ FV s then
      .lam y (sub x s t1)           -- case 3
    else
      let y' := fresh y t1
      sub x s (.lam y' (sub y (.var y') t1))
  | .app t1 t2 =>
    .app (sub x s t1) (sub x s t2)  -- case 4


def eval : LTerm → LTerm
  -- E-AppAbs
  | .app (.lam x t12) v2 =>
    sub x v2 t12
  | .app t1 t2 =>
    if isValue t1 then
      -- E-App2
      let t2' := (eval t2)
      .app t1 t2'
    else
      -- E-App1
      let t1' := (eval t1)
      .app t1' t2
  | t => t

open Lean Elab Meta PrettyPrinter Delaborator

declare_syntax_cat ul_term
syntax ident                    : ul_term
syntax "λ " ident "." ul_term    : ul_term
syntax:50 ul_term:50 ul_term:51 : ul_term
syntax "(" ul_term ")"          : ul_term
syntax "[ul_term|" ul_term "]"  : term

macro_rules
  | `([ul_term| $x:ident ]) =>
    `(LTerm.var $(Lean.quote (toString x.getId)))
  | `([ul_term| λ $x:ident . $t:ul_term ]) =>
    `(LTerm.lam $(Lean.quote (toString x.getId)) [ul_term| $t])
  | `([ul_term| $t1:ul_term $t2:ul_term]) =>
    `(LTerm.app [ul_term| $t1] [ul_term| $t2])
  | `([ul_term| ($t:ul_term)]) => `([ul_term| $t])

@[app_unexpander LTerm.var]
def unexpandVar : Unexpander
  | `($_var $x:str) =>
    let str := x.getString
    let name := mkIdent $ Name.mkSimple str
    `([ul_term| $(⟨name.raw⟩)])
  | _ => throw ()

@[app_unexpander LTerm.lam]
def unexpandLam : Unexpander
  | `($_lam $x:str [ul_term| $t:ul_term ]) =>
    let str := x.getString
    let name := mkIdent $ Name.mkSimple str
    `([ul_term| λ $name . $t])
  | _ => throw ()

@[app_unexpander LTerm.app]
def unexpandApp : Unexpander
  | `($_app [ul_term| $f:ul_term] [ul_term| $arg:ul_term]) =>
    `([ul_term| ($f) ($arg)])
  | _ => throw ()

#check [ul_term| (λ x . x) (z y)]
#eval eval <| [ul_term| (λ x . x) (z y) ]
#eval sub "x" [ul_term| y z] [ul_term| λ y . x y]
