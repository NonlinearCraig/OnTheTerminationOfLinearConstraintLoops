import SLC.Budgets

/-! Control-block words for the finite graph implementation of §2. -/

namespace SLC.Blocks

variable {H O X : Type}

inductive Shape (O : Type)
  | single (a : O)
  | init (a b c d e f g h : O)
  | slot (first body x y z : O)

def word : Shape O → Nat → List O
  | .single a, _ => [a]
  | .init a b c d e f g h, _ => [a,b,c,d,e,f,g,h]
  | .slot a b c d e, r => a :: (List.replicate r b ++ [c,d,e])

def Trace (R : X → O → X → Prop) : X → List O → X → Prop
  | x, [], y => x = y
  | x, a::as, y => ∃ u, R x a u ∧ Trace R u as y

def Block (R : X → O → X → Prop) (f : H → Bool → H × Shape O) (x y : H × X) : Prop :=
  ∃ b k, (f x.1 b).1 = y.1 ∧ Trace R x.2 (word (f x.1 b).2 k) y.2

end SLC.Blocks
