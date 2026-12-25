module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Completing a matrix by an orthonormal basis of its kernel

* `norm_det_le_prod`: **Hadamard's inequality** `‖det A‖ ≤ ∏_i ‖row i‖` (Euclidean norms).
* `exists_completion`: if an `I × J` matrix `A` has a right inverse and `J ≃ I ⊕ Fin M`, there are `M`
  vectors `E m`, of Euclidean norm `1`, such that `‖p‖² = Σ_m |Σ_j E_{mj} p_j|²` whenever `A p = 0`,
  and the square matrix with rows `A` and `E` is invertible.
-/

@[expose] public section

open Matrix Finset

namespace Matveev

variable {𝕜 : Type*} [RCLike 𝕜]

section Hadamard

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
lemma prod_le_one_of_sum_le (z : κ → ℝ) (hz : ∀ i, 0 ≤ z i) (hs : ∑ i, z i ≤ Fintype.card κ) :
    ∏ i, z i ≤ 1 := by
  rcases isEmpty_or_nonempty κ with h | h
  · simp
  have hn : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have h1 := Real.geom_mean_le_arith_mean univ (fun _ : κ ↦ (1 : ℝ)) z (fun _ _ ↦ zero_le_one)
    (by simpa using hn) (fun i _ ↦ hz i)
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
  have hP : 0 ≤ ∏ i, z i := prod_nonneg fun i _ ↦ hz i
  have h2 : (∏ i, z i) ^ ((Fintype.card κ : ℝ)⁻¹) ≤ 1 :=
    h1.trans ((div_le_one hn).mpr hs)
  calc ∏ i, z i = ((∏ i, z i) ^ ((Fintype.card κ : ℝ)⁻¹)) ^ Fintype.card κ :=
        (Real.rpow_inv_natCast_pow hP Fintype.card_ne_zero).symm
    _ ≤ 1 := pow_le_one₀ (Real.rpow_nonneg hP _) h2

open scoped ComplexOrder in
/-- Hadamard's inequality for rows of norm at most `1`. -/
lemma norm_det_le_one (B : Matrix κ κ 𝕜) (hB : ∀ i, ∑ j, ‖B i j‖ ^ 2 ≤ 1) : ‖B.det‖ ≤ 1 := by
  have hG := posSemidef_self_mul_conjTranspose B
  have hdet : (B * Bᴴ).det = ((‖B.det‖ ^ 2 : ℝ) : 𝕜) := by
    rw [det_mul, det_conjTranspose, RCLike.star_def, RCLike.mul_conj]
    push_cast
    rfl
  have htr : (B * Bᴴ).trace = ((∑ i, ∑ j, ‖B i j‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, RCLike.star_def,
      RCLike.mul_conj]
    push_cast
    rfl
  have h1 : ‖B.det‖ ^ 2 = ∏ i, hG.1.eigenvalues i := by
    have h := hG.1.det_eq_prod_eigenvalues
    rw [hdet] at h
    exact_mod_cast h
  have h2 : ∑ i, ∑ j, ‖B i j‖ ^ 2 = ∑ i, hG.1.eigenvalues i := by
    have h := hG.1.trace_eq_sum_eigenvalues
    rw [htr] at h
    exact_mod_cast h
  have h3 : ‖B.det‖ ^ 2 ≤ 1 := by
    rw [h1]
    refine prod_le_one_of_sum_le _ hG.eigenvalues_nonneg ?_
    rw [← h2]
    calc ∑ i, ∑ j, ‖B i j‖ ^ 2 ≤ ∑ _i : κ, (1 : ℝ) := sum_le_sum fun i _ ↦ hB i
      _ = _ := by simp
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp h3

/-- **Hadamard's inequality**: the determinant is at most the product of the Euclidean norms of the
rows. -/
theorem norm_det_le_prod (A : Matrix κ κ 𝕜) : ‖A.det‖ ≤ ∏ i, √(∑ j, ‖A i j‖ ^ 2) := by
  by_cases h0 : ∃ i, ∑ j, ‖A i j‖ ^ 2 = 0
  · obtain ⟨i, hi⟩ := h0
    have hrow : ∀ j, A i j = 0 := fun j ↦ by
      have := (sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖A i j‖).mp hi j (mem_univ j)
      simpa using this
    rw [det_eq_zero_of_row_eq_zero i hrow, norm_zero]
    exact prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  push Not at h0
  have hpos : ∀ i, 0 < ∑ j, ‖A i j‖ ^ 2 := fun i ↦
    lt_of_le_of_ne (sum_nonneg fun _ _ ↦ sq_nonneg _) (h0 i).symm
  set c : κ → ℝ := fun i ↦ √(∑ j, ‖A i j‖ ^ 2) with hc
  have hc0 : ∀ i, 0 < c i := fun i ↦ Real.sqrt_pos.mpr (hpos i)
  set B : Matrix κ κ 𝕜 := of fun i j ↦ ((c i)⁻¹ : 𝕜) * A i j with hBdef
  have hAB : A = of fun i j ↦ (c i : 𝕜) * B i j := by
    ext i j
    have : (c i : 𝕜) ≠ 0 := by exact_mod_cast (hc0 i).ne'
    simp [hBdef, this]
  have hB : ∀ i, ∑ j, ‖B i j‖ ^ 2 ≤ 1 := fun i ↦ by
    have : ∀ j, ‖B i j‖ ^ 2 = (c i ^ 2)⁻¹ * ‖A i j‖ ^ 2 := fun j ↦ by
      rw [hBdef, of_apply, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hc0 i), mul_pow,
        inv_pow]
    simp only [this]
    rw [← mul_sum, hc, Real.sq_sqrt (hpos i).le, inv_mul_cancel₀ (hpos i).ne']
  have hP : 0 ≤ ∏ i, c i := prod_nonneg fun i _ ↦ (hc0 i).le
  calc ‖A.det‖ = (∏ i, c i) * ‖B.det‖ := by
        rw [hAB, det_mul_column, norm_mul, norm_prod]
        congr 1
        refine prod_congr rfl fun i _ ↦ ?_
        rw [RCLike.norm_ofReal, abs_of_pos (hc0 i)]
    _ ≤ (∏ i, c i) * 1 := by gcongr; exact norm_det_le_one B hB
    _ = _ := mul_one _

end Hadamard

section Completion

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The square matrix with rows `A` and `E`, for `e : J ≃ I ⊕ Fin M`. -/
def stack {R : Type*} {M : ℕ} (e : J ≃ I ⊕ Fin M) (A : Matrix I J R) (E : Fin M → J → R) :
    Matrix J J R :=
  of fun r j ↦ Sum.elim (fun i ↦ A i j) (fun m ↦ E m j) (e r)

omit [DecidableEq J] in
/-- See the module docstring. -/
theorem exists_completion {M : ℕ} (e : J ≃ I ⊕ Fin M) (A : Matrix I J 𝕜) (B : Matrix J I 𝕜)
    (hAB : A * B = 1) :
    ∃ E : Fin M → J → 𝕜, (∀ m, ∑ j, ‖E m j‖ ^ 2 = 1) ∧
      ∀ p : J → 𝕜, A *ᵥ p = 0 → ∑ j, ‖p j‖ ^ 2 = ∑ m, ‖∑ j, E m j * p j‖ ^ 2 := by
  let T : EuclideanSpace 𝕜 J →ₗ[𝕜] (I → 𝕜) :=
    A.mulVecLin ∘ₗ (WithLp.linearEquiv 2 𝕜 (J → 𝕜)).toLinearMap
  have hT : ∀ p, T p = A *ᵥ p.ofLp := fun p ↦ rfl
  have hsurj : LinearMap.range T = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨WithLp.toLp 2 (B *ᵥ y), ?_⟩
    rw [hT, mulVec_mulVec, hAB, one_mulVec]
  have hfin : Module.finrank 𝕜 (LinearMap.ker T) = M := by
    have h := LinearMap.finrank_range_add_finrank_ker T
    rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, finrank_euclideanSpace,
      Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin] at h
    omega
  let b := (stdOrthonormalBasis 𝕜 (LinearMap.ker T)).reindex (finCongr hfin)
  refine ⟨fun m j ↦ star ((b m : EuclideanSpace 𝕜 J).ofLp j), fun m ↦ ?_, fun p hp ↦ ?_⟩
  · have h : ‖(b m : EuclideanSpace 𝕜 J)‖ = 1 := b.orthonormal.1 m
    have h2 := EuclideanSpace.norm_sq_eq (b m : EuclideanSpace 𝕜 J)
    rw [h, one_pow] at h2
    simp only [norm_star]
    exact h2.symm
  · let x : LinearMap.ker T := ⟨WithLp.toLp 2 p, by rw [LinearMap.mem_ker, hT]; exact hp⟩
    have h := b.sum_sq_norm_inner_right x
    have h2 : ‖x‖ ^ 2 = ∑ j, ‖p j‖ ^ 2 := by
      rw [show ‖x‖ = ‖(x : EuclideanSpace 𝕜 J)‖ from rfl, EuclideanSpace.norm_sq_eq]
    rw [← h2, ← h]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [Submodule.coe_inner, PiLp.inner_apply]
    congr 2
    refine sum_congr rfl fun j _ ↦ ?_
    simp [x, mul_comm]

omit [DecidableEq I] in
/-- The determinant of the stacked matrix is at most the product of the norms of the rows of `A`. -/
theorem norm_det_stack_le {M : ℕ} (e : J ≃ I ⊕ Fin M) (A : Matrix I J 𝕜) (E : Fin M → J → 𝕜)
    (hE : ∀ m, ∑ j, ‖E m j‖ ^ 2 = 1) :
    ‖(stack e A E).det‖ ≤ ∏ i, √(∑ j, ‖A i j‖ ^ 2) := by
  refine (norm_det_le_prod _).trans_eq ?_
  rw [← e.symm.prod_comp, Fintype.prod_sum_type]
  simp [stack, hE]

omit [Fintype I] [DecidableEq I] in
/-- The stacked matrix is invertible. -/
theorem det_stack_ne_zero {M : ℕ} (e : J ≃ I ⊕ Fin M) (A : Matrix I J 𝕜) (E : Fin M → J → 𝕜)
    (hE : ∀ p : J → 𝕜, A *ᵥ p = 0 → ∑ j, ‖p j‖ ^ 2 = ∑ m, ‖∑ j, E m j * p j‖ ^ 2) :
    (stack e A E).det ≠ 0 := by
  intro h
  obtain ⟨p, hp0, hp⟩ := exists_mulVec_eq_zero_iff.mpr h
  have hAp : A *ᵥ p = 0 := by
    funext i
    have := congrFun hp (e.symm (Sum.inl i))
    simpa [stack, mulVec, dotProduct] using this
  have hEp : ∀ m, ∑ j, E m j * p j = 0 := fun m ↦ by
    have := congrFun hp (e.symm (Sum.inr m))
    simpa [stack, mulVec, dotProduct] using this
  have h0 := hE p hAp
  simp only [hEp, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sum_const_zero] at h0
  apply hp0
  funext j
  have := (sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖p j‖).mp h0 j (mem_univ j)
  simpa using this

end Completion

end Matveev
