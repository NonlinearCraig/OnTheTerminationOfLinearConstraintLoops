import SLC.Paper.SeparationInverseCore
import SLC.Paper.AffinePolya

/-! # Recovering nonnegative polynomial certificates in Theorem 24 -/

namespace SLC.Saturated
open Matrix Polynomial Finset
noncomputable section

/-- The inverse change of variables, followed by a common Pólya multiplier,
preserves the pencil, exact support and the required strict objective. -/
theorem inverse {s n : ℕ} {A B : Fin s → Fin n → ℝ} {c : Fin s → ℝ}
    {p : Fin s → ℝ[X]} {ranking : Bool} (sol : pencil A B *ᵥ p = 0)
    (pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i, 0 < (p i).eval t)
    (obj : 0 < c ⬝ᵥ (fun i => (p i).eval (point ranking))) :
    ∃ (d : ℕ) (Z : Fin s → ℝ[X]), Dual.PolyKernel A B d Z ∧ (∀ i, Z i ≠ 0) ∧
      0 < ∑ i, (if ranking then (Z i).coeff 0 else Dual.atOne (Z i)) * c i := by
  obtain ⟨d, size⟩ := Inverse.bounded p
  let q := fun i => Inverse.lift d (p i)
  have hq (i) (z : ℝ) (hz : 0 < z) : 0 < (q i).eval z := by
    have den := add_pos (zero_lt_one : (0 : ℝ) < 1) hz
    have mem : z / (1+z) ∈ Set.Ioo (0:ℝ) 1 :=
      ⟨div_pos hz den, (div_lt_one den).mpr (lt_add_of_pos_left _ one_pos)⟩
    unfold q
    rw [Inverse.eval_lift (size i) z hz.le]
    exact mul_pos (pow_pos den _) (pos _ mem i)
  obtain ⟨N, nonneg⟩ := polya_family q hq
  let Z := fun i => (1+X)^N * q i
  have ev (i) (z : ℝ) (hz : 0 ≤ z) :
      (Z i).eval z = (1+z)^(N+d) * (p i).eval (z / (1+z)) := by
    simp only [Z, q, eval_mul, eval_pow, eval_add, eval_one, eval_X,
      Inverse.eval_lift (size i) z hz, pow_add, mul_assoc]
  obtain ⟨m, supp⟩ := Inverse.bounded Z
  refine ⟨m, Z, ⟨supp, nonneg N le_rfl, Inverse.kernel sol ev⟩, ?_, Inverse.objective obj ev⟩
  intro i zero
  have hi : 0 < (Z i).eval 1 := by
    simp only [Z, eval_mul, eval_pow, eval_add, eval_one, eval_X]
    exact mul_pos (by positivity) (hq i 1 one_pos)
  rw [zero, eval_zero] at hi
  exact lt_irrefl _ hi

end
end SLC.Saturated
