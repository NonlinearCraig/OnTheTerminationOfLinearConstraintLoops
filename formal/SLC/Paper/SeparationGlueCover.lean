import SLC.Paper.SeparationGlueBump

/-! # Gluing local polynomial solutions on the closed unit interval -/

namespace SLC.Saturated
open Matrix Polynomial Finset Filter Topology
noncomputable section

variable {n s : ℕ} {L : Matrix (Fin n) (Fin s) ℝ[X]} {c : Fin s → ℝ} {x : ℝ}

private theorem positive_of_large_summand {ι : Type} (S : Finset ι) (v : ι → ℝ)
    {a : ℝ} (ha : 0 < a) (lower : ∀ j ∈ S, -a ≤ v j)
    {j : ι} (hj : j ∈ S) (large : (S.card : ℝ) * a < v j) : 0 < ∑ k ∈ S, v k := by
  have nonneg (k) (hk : k ∈ S) : 0 ≤ v k + a := by linarith only [lower k hk]
  have bound := Finset.single_le_sum nonneg hj
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at bound
  linarith only [large, bound, ha]

/-- Patches carrying a common lower bound and a locally positive margin give one
polynomial solution. The designated patch at `x` is included even when a
finite subcover could omit it. -/
theorem glue_cover {m : ℝ → ℝ} (hm : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < m t)
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (patches : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ p : Fin s → ℝ[X], L *ᵥ p = 0 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i, -m t ≤ (p i).eval t) ∧
      (∃ δ > 0, ∀ᶠ t in 𝓝[Set.Ioo 0 1] u, ∀ i, δ * m t ≤ (p i).eval t) ∧
      0 ≤ c ⬝ᵥ (fun i => (p i).eval x) ∧ (u = x → 0 < c ⬝ᵥ (fun i => (p i).eval x))) :
    ∃ p, L *ᵥ p = 0 ∧ (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i, 0 < (p i).eval t) ∧
      0 < c ⬝ᵥ (fun i => (p i).eval x) := by
  classical
  let I := Set.Icc (0 : ℝ) 1
  have localdata (u : I) : ∃ U : Set ℝ, IsOpen U ∧ (u : ℝ) ∈ U ∧
      ∀ K : ℕ, ∃ p : Fin s → ℝ[X], L *ᵥ p = 0 ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i, -m t ≤ (p i).eval t) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∈ U → ∀ i, (K : ℝ) * m t < (p i).eval t) ∧
        0 ≤ c ⬝ᵥ (fun i => (p i).eval x) ∧
        ((u : ℝ) = x → 0 < c ⬝ᵥ (fun i => (p i).eval x)) := by
    obtain ⟨p, ker, low, ⟨δ, hd, good⟩, obj, obj'⟩ := patches u u.property
    obtain ⟨U, op, mem, h⟩ := amplify_patch hm u.property hx p low hd good
    refine ⟨U, op, mem, fun K => ?_⟩
    obtain ⟨a, pos, bound, large⟩ := h K
    refine ⟨a • p, by rw [Matrix.mulVec_smul, ker, smul_zero], ?_, ?_, ?_⟩
    · simpa only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul] using bound
    · simpa only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul] using large
    · have ev : (fun i => ((a • p) i).eval x) = a.eval x • (fun i => (p i).eval x) := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul]
      rw [ev, dotProduct_smul, smul_eq_mul]
      exact ⟨mul_nonneg pos.le obj, fun heq => mul_pos pos (obj' heq)⟩
  choose U op center data using localdata
  have covers : I ⊆ ⋃ u : I, U u :=
    fun t ht => Set.mem_iUnion.mpr ⟨⟨t, ht⟩, center ⟨t, ht⟩⟩
  obtain ⟨T, cov⟩ := isCompact_Icc.elim_finite_subcover U op covers
  let z : I := ⟨x, hx⟩
  let S := insert z T
  choose p ker bound large obj obj' using fun u => data u S.card
  refine ⟨∑ u ∈ S, p u, ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_sum]
    exact Finset.sum_eq_zero (fun u _ => ker u)
  · intro t ht i
    obtain ⟨j, hj, ball⟩ := Set.mem_iUnion₂.mp (cov (Set.Ioo_subset_Icc_self ht))
    rw [Finset.sum_apply, Polynomial.eval_finset_sum]
    exact positive_of_large_summand S (fun u => (p u i).eval t) (hm t ht)
      (fun u _ => bound u t ht i) (mem_insert_of_mem hj) (large j t ht ball i)
  · have eq : (fun i => ((∑ u ∈ S, p u) i).eval x) =
        ∑ u ∈ S, (fun i => (p u i).eval x) := by
      funext i
      rw [Finset.sum_apply, Polynomial.eval_finset_sum, Finset.sum_apply]
    rw [eq, dotProduct_sum]
    exact Finset.sum_pos' (fun u _ => obj u) ⟨z, mem_insert_self _ _, obj' z rfl⟩

end
end SLC.Saturated
