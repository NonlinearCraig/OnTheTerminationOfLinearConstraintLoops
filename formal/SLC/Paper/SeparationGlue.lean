import SLC.Paper.SeparationGlueCover
import SLC.Paper.SaturatedPatch

/-! # Global polynomial witness for the sufficiency direction of Theorem 24 -/

namespace SLC.Saturated
open Matrix Polynomial Finset Filter Topology
noncomputable section

variable {n s : ℕ} {L : Matrix (Fin n) (Fin s) ℝ[X]} {c : Fin s → ℝ} {x : ℝ}

/-- A polynomial kernel vector positive throughout the open interval, with
strictly positive objective at the given point of the closed interval. -/
theorem LocalFamily.glue (f : LocalFamily L c x) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p, L *ᵥ p = 0 ∧ (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i, 0 < (p i).eval t) ∧
      0 < c ⬝ᵥ (fun i => (p i).eval x) := by
  obtain ⟨m, hm, patches⟩ := f.patches hx
  exact glue_cover hm hx patches

end
end SLC.Saturated
