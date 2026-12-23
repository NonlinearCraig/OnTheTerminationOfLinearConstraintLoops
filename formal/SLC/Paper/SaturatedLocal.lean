import SLC.Paper.SaturatedEndpoint

/-! # Local polynomial families for the sufficiency direction of Theorem 24 -/

namespace SLC.Saturated
open Matrix Polynomial Finset Filter Topology
noncomputable section

def LocalFamily {n s : ℕ} (L : Matrix (Fin n) (Fin s) ℝ[X]) (c : Fin s → ℝ) (x : ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0:ℝ) 1, ∃ p : Fin s → ℝ[X], L *ᵥ p = 0 ∧
    (∀ᶠ t in 𝓝[Set.Ioo 0 1] u, ∀ i, 0 < (p i).eval t) ∧
    (u = x → 0 < c ⬝ᵥ (fun i => (p i).eval x))

end
end SLC.Saturated
