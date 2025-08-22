import Lean

inductive EType where
  | nat
  | bool

mutual
structure EExpr where
  node: EExpr.Node
  type: EType

inductive EExpr.Node where
  | var (name: String)
  | add (lhs: EExpr) (rhs: EExpr)
  | nlit (val: Nat)
  | blit (val: Bool)
end

def EExpr.nlit (val: Nat) : EExpr := {
    node := EExpr.Node.nlit val,
    type := EType.nat
  }

def EExpr.add (lhs: EExpr) (rhs : EExpr) (_ : lhs.type = rhs.type) : EExpr := {
    node := EExpr.Node.add lhs rhs,
    type := lhs.type
  }


-- inductive EExpr.Node' (E' : Type) where
--   | var (name: String)
--   | add (lhs: E') (rhs: E')
--   | lit (val: Nat)

-- structure Untyped where
--   node : EExpr.Node' Unit

-- abbrev E := EExpr.Node' (EExpr.Node' Unit)
