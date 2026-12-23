import SLC.Paper.MarkovTestDefs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! # The three kinds of columns in the orbit list of Theorem 51 -/

namespace SLC.Markov
noncomputable section
variable {m r : ℕ} {K : Type} [Field K]

/-- The guard rows, a slack column, and the negative target. -/
def entry (v : Fin m → Fin r → K) (b : Fin r → K) (d : K) :
    Fin m ⊕ Bool → Fin (r+1) → K
  | .inl i => Fin.snoc (v i) 1
  | .inr false => Fin.snoc 0 1
  | .inr true => Fin.snoc (-(d • b)) (-1)

def orbitList (v : ℕ → Fin m → Fin r → K) (b : Fin r → K) (J : K) (k : ℕ)
    (t : Fin (k+1) × (Fin m ⊕ Bool)) : Fin (r+1) → K :=
  entry (v t.1.val) b (J ^ t.1.val)⁻¹ t.2

end
end SLC.Markov
