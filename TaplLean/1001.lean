import Lean

-- From https://jesper.sikanda.be/posts/1001-syntax-representations.html

namespace DeBruijnSyntax

inductive Term where
  | var : Nat -> Term
  | lam : Term -> Term
  | app : Term -> Term -> Term

-- λ f. λ x. f x
example := Term.lam (.lam (.app (.var 1) (.var 0)))

end DeBruijnSyntax


namespace LocallyNameless

abbrev Name := String

inductive Term where
  | bound : Nat -> Term
  | free  : Name -> Term
  | lam   : Term -> Term
  | app   : Term -> Term -> Term

def openUnder (k : Nat)  (x : Name) : Term -> Term
  | .bound n => if k = n then .free x else .bound n
  | .free y => .free y
  | .lam u => .lam (openUnder (k+1) x u)
  | .app u v => .app (openUnder k x u) (openUnder k x v)

def openT := openUnder 0

def closeUnder (k : Nat) (x : Name) : Term -> Term
  | .bound n => .bound n
  | .free y => if x = y then .bound k else .free y
  | .lam u => .lam (closeUnder (k+1) x u)
  | .app u v => .app (closeUnder k x u) (closeUnder k x v)

def closeT := closeUnder 0

-- λ f. λ x. f x
example := Term.lam (closeT "f" (
  .lam (closeT "x" (
    .app (.free "f") (.free "x")
  ))
))

end LocallyNameless


namespace PHOAS

inductive Term (V : Type) where
  | var : V -> Term V
  | lam : (V -> Term V) -> Term V
  | app : Term V -> Term V -> Term V

-- λ f. λ x. f x
example := fun V =>
  Term.lam (fun f : V => .lam (fun x : V => .app (.var f) (.var x)))

end PHOAS


namespace WellScopedDB

inductive Term : Nat -> Type where
  | var : Fin n -> Term n
  | lam : Term (n.succ) -> Term n
  | app : Term n -> Term n -> Term n

-- λ f. λ x. f x
example := (Term.lam (.lam (.app (.var 1) (.var 0))): Term 0)

end WellScopedDB


namespace WellScopedNames

abbrev Scope := List String

inductive Term : Scope -> Type where
  | var : (x: String) -> x ∈ s -> Term s
  | lam : (x: String) -> Term (x :: s) -> Term s
  | app : Term s -> Term s -> Term s



-- λ f. λ x. f x
example := (Term.lam "f" (
  .lam "x" (
    .app (.var "f" ?_) (.var "x" ?_)
  )
) : Term [])

end WellScopedNames
