import SLC.Paper.SaturatedLocal

/-! # Polynomial weights for compact gluing in Theorem 24

A power of a quadratic can amplify one patch on a smaller ball while keeping
its negative part under the original pointwise bound everywhere else.
-/

namespace SLC.Saturated
open Matrix Polynomial Finset Filter Topology
noncomputable section

variable {n s : ℕ} {L : Matrix (Fin n) (Fin s) ℝ[X]} {c : Fin s → ℝ} {x : ℝ}

/-- Turn an arbitrarily small positive local margin into any requested
multiple. The neighborhood is independent of the requested multiple. -/
theorem amplify_patch {m : ℝ → ℝ} (hm : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < m t)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (p : Fin s → ℝ[X])
    (bound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i, -m t ≤ (p i).eval t)
    {δ : ℝ} (hd : 0 < δ)
    (margin : ∀ᶠ t in 𝓝[Set.Ioo 0 1] u, ∀ i, δ * m t ≤ (p i).eval t) :
    ∃ U : Set ℝ, IsOpen U ∧ u ∈ U ∧ ∀ K : ℕ, ∃ a : ℝ[X], 0 < a.eval x ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i, -m t ≤ a.eval t * (p i).eval t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∈ U → ∀ i, (K : ℝ) * m t < a.eval t * (p i).eval t) := by
  obtain ⟨r, hr, good⟩ := Metric.mem_nhdsWithin_iff.mp margin
  have rsq : 0 < r ^ 2 := pow_pos hr 2
  let b : ℝ[X] := C (1 + r ^ 2) - (X - C u) ^ 2
  have beval (t : ℝ) : b.eval t = 1 + r ^ 2 - (t - u) ^ 2 := by
    simp [b]
  have bpos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < b.eval t := by
    have d : (t - u) ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [sq_le_sq, abs_one, abs_le]
      constructor <;> linarith only [ht.1, ht.2, hu.1, hu.2]
    rw [beval]
    linarith only [rsq, d]
  refine ⟨Metric.ball u (r/2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr), ?_⟩
  intro K
  have one : (1 : ℝ) < 1 + r ^ 2 / 2 := lt_add_of_pos_right _ (half_pos rsq)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((K : ℝ) / δ) one
  refine ⟨b ^ N, by rw [eval_pow]; exact pow_pos (bpos x hx) _, ?_, ?_⟩
  · intro t ht i
    have pos := bpos t (Set.Ioo_subset_Icc_self ht)
    rw [eval_pow]
    by_cases h : t ∈ Metric.ball u r
    · have hp : δ * m t ≤ (p i).eval t := good ⟨h, ht⟩ i
      exact (neg_nonpos.mpr (hm t ht).le).trans
        (mul_nonneg (pow_nonneg pos.le N) ((mul_pos hd (hm t ht)).le.trans hp))
    · have small : b.eval t ≤ 1 := by
        rw [Metric.mem_ball, Real.dist_eq, not_lt] at h
        have d : r ^ 2 ≤ (t - u) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hr])
        rw [beval]
        linarith only [d]
      calc
        -m t = 1 * (-m t) := (one_mul _).symm
        _ ≤ b.eval t ^ N * (-m t) :=
          mul_le_mul_of_nonpos_right (pow_le_one₀ pos.le small) (neg_nonpos.mpr (hm t ht).le)
        _ ≤ b.eval t ^ N * (p i).eval t :=
          mul_le_mul_of_nonneg_left (bound t ht i) (pow_nonneg pos.le N)
  · intro t ht h i
    rw [Metric.mem_ball, Real.dist_eq] at h
    have d : (t-u)^2 < (r/2)^2 := sq_lt_sq.mpr (by rwa [abs_of_pos (half_pos hr)])
    have large : 1 + r ^ 2 / 2 ≤ b.eval t := by
      rw [beval]
      linarith only [d, rsq]
    have near : t ∈ Metric.ball u r := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact h.trans (half_lt_self hr)
    have hp : δ * m t ≤ (p i).eval t := good ⟨near, ht⟩ i
    have pow := pow_le_pow_left₀ (zero_le_one.trans one.le) large N
    have klt := (div_lt_iff₀ hd).mp (hN.trans_le pow)
    rw [eval_pow]
    calc
      (K : ℝ) * m t < (b.eval t ^ N * δ) * m t := mul_lt_mul_of_pos_right klt (hm t ht)
      _ = b.eval t ^ N * (δ * m t) := mul_assoc _ _ _
      _ ≤ b.eval t ^ N * (p i).eval t :=
        mul_le_mul_of_nonneg_left hp (pow_nonneg (bpos t (Set.Ioo_subset_Icc_self ht)).le N)

end
end SLC.Saturated
