module

public import Matveev.SuccMinima
public import Matveev.Cited.Blichfeldt
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Short vectors in a lattice with bounded minors

`docs/blueprint/zero-estimate.md`, Step 7. Let `l_1, …, l_ν ∈ ℤ^ι` be independent, `n = |ι|`, and `A_j > 0`. If
`|det (l_{i, J k})| ∏ A_{J k} ≤ Δ` for all choices `J` of `ν` coordinates, there are `ν` independent vectors `Z_i` in the lattice with

`∏_i Σ_j A_j |Z_{ij}| ≤ 2^ν n^{ν/2} π^{−ν/2} (ν/2)! binom(n, ν)^{1/2} Δ`   (`exists_short`).

The proof uses Minkowski's second theorem (`SuccMinima.exists_minima`), the volume of the ball, and the identity
`ν! det(BᵀB) = Σ_f det(B_f)²` over all `f : Fin ν → ι` (`factorial_mul_det`).
-/

@[expose] public section

open MeasureTheory Module Set
open scoped Pointwise

namespace Matveev.ZeroShort

section CauchyBinet

variable {ι : Type*} [Fintype ι] {ν : ℕ}

/-- The identity of Cauchy and Binet, without subsets. -/
theorem factorial_mul_det (B : Matrix ι (Fin ν) ℝ) :
    (ν.factorial : ℝ) * (B.transpose * B).det = ∑ f : Fin ν → ι, (B.submatrix f id).det ^ 2 := by
  classical
  -- expansion along the rows
  have h1 : (B.transpose * B).det = ∑ f : Fin ν → ι, (∏ a, B (f a) a) * (B.submatrix f id).det := by
    have h2 : (B.transpose * B) = Matrix.of fun a ↦ ∑ j, B j a • B j := by
      ext a b
      simp [Matrix.mul_apply, Finset.sum_apply]
    rw [h2]
    show Matrix.detRowAlternating (fun a ↦ ∑ j, B j a • B j) = _
    have h3 := (Matrix.detRowAlternating (n := Fin ν) (R := ℝ)).toMultilinearMap.map_sum
      (fun (a : Fin ν) (j : ι) ↦ B j a • B j)
    refine h3.trans (Finset.sum_congr rfl fun f _ ↦ ?_)
    exact (Matrix.detRowAlternating (n := Fin ν) (R := ℝ)).toMultilinearMap.map_smul_univ
      (fun a ↦ B (f a) a) (fun a ↦ B (f a))
  -- symmetrization
  have h2 : ∀ σ : Equiv.Perm (Fin ν), (B.transpose * B).det =
      ∑ f : Fin ν → ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ a, B (f (σ a)) a) * (B.submatrix f id).det := by
    intro σ
    rw [h1, ← (Equiv.arrowCongr σ.symm (Equiv.refl ι)).sum_comp]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have h3 : (Equiv.arrowCongr σ.symm (Equiv.refl ι)) f = fun a ↦ f (σ a) := by
      funext a
      simp [Equiv.arrowCongr]
    rw [h3]
    have h4 : (B.submatrix (fun a ↦ f (σ a)) id) = (B.submatrix f id).submatrix σ id := rfl
    rw [h4, Matrix.det_permute]
    ring
  calc (ν.factorial : ℝ) * (B.transpose * B).det = ∑ _σ : Equiv.Perm (Fin ν), (B.transpose * B).det := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ σ : Equiv.Perm (Fin ν), ∑ f : Fin ν → ι,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ a, B (f (σ a)) a) * (B.submatrix f id).det :=
        Finset.sum_congr rfl fun σ _ ↦ h2 σ
    _ = ∑ f : Fin ν → ι, (B.submatrix f id).det ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [← Finset.sum_mul, sq]
        congr 1
        rw [Matrix.det_apply']
        rfl

/-- The Gram determinant and the minors. -/
theorem det_le (B : Matrix ι (Fin ν) ℝ) {Δ : ℝ}
    (h : ∀ J : Fin ν ↪ ι, |(B.submatrix J id).det| ≤ Δ) :
    (B.transpose * B).det ≤ (Fintype.card ι).choose ν * Δ ^ 2 := by
  classical
  have h1 := factorial_mul_det B
  have h2 : ∑ f : Fin ν → ι, (B.submatrix f id).det ^ 2 ≤
      ∑ f ∈ Finset.univ.filter (fun f : Fin ν → ι ↦ Function.Injective f), Δ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f : Fin ν → ι ↦ Function.Injective f)]
    have h3 : ∑ f ∈ Finset.univ.filter (fun f : Fin ν → ι ↦ ¬ Function.Injective f),
        (B.submatrix f id).det ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun f hf ↦ ?_
      have hf' := (Finset.mem_filter.mp hf).2
      rw [Function.not_injective_iff] at hf'
      obtain ⟨a, a', haa, hne⟩ := hf'
      rw [Matrix.det_zero_of_row_eq hne (by funext b; simp [haa])]
      ring
    rw [h3, add_zero]
    refine Finset.sum_le_sum fun f hf ↦ ?_
    have hf' := (Finset.mem_filter.mp hf).2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h ⟨f, hf'⟩) 2
  have h3 : (Finset.univ.filter (fun f : Fin ν → ι ↦ Function.Injective f)).card =
      ν.factorial * (Fintype.card ι).choose ν := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, ← Fintype.card_subtype,
      Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin ν) ι), Fintype.card_embedding_eq,
      Fintype.card_fin]
  rw [Finset.sum_const, h3, nsmul_eq_mul, ← h1] at h2
  have h4 : (0 : ℝ) < ν.factorial := by exact_mod_cast ν.factorial_pos
  push_cast at h2
  rw [mul_assoc] at h2
  exact le_of_mul_le_mul_left h2 h4

end CauchyBinet

/-- A root of a positive semidefinite matrix. -/
lemma exists_root {ν : ℕ} {S : Matrix (Fin ν) (Fin ν) ℝ} (hS : S.PosSemidef) :
    ∃ Q : Matrix (Fin ν) (Fin ν) ℝ, S = Q.conjTranspose * Q := by
  have hs := hS.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  set U : Matrix (Fin ν) (Fin ν) ℝ := (hS.1.eigenvectorUnitary : Matrix (Fin ν) (Fin ν) ℝ) with hU
  set D : Matrix (Fin ν) (Fin ν) ℝ := Matrix.diagonal fun i ↦ √(hS.1.eigenvalues i) with hD
  refine ⟨D * star U, ?_⟩
  have h1 : D.conjTranspose = D := by
    rw [hD, Matrix.diagonal_conjTranspose]
    congr 1
  have h2 : D * D = Matrix.diagonal (RCLike.ofReal ∘ hS.1.eigenvalues) := by
    rw [hD, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hS.eigenvalues_nonneg i)
  rw [Matrix.conjTranspose_mul, h1, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc D D, h2]
  conv_lhs => rw [hs]
  rw [Matrix.mul_assoc]
  rfl

section Ball

variable {ν : ℕ}

/-- The volume of a Euclidean ball, in `Fin ν → ℝ`. -/
lemma volume_euclid (hν : 1 ≤ ν) (r : ℝ) :
    volume {u : Fin ν → ℝ | √(∑ i, u i ^ 2) < r} =
      (.ofReal r) ^ ν * .ofReal (√Real.pi ^ ν / Real.Gamma ((ν : ℝ) / 2 + 1)) := by
  have hne : Nonempty (Fin ν) := ⟨⟨0, hν⟩⟩
  have h1 := EuclideanSpace.volume_ball (Fin ν) (0 : EuclideanSpace ℝ (Fin ν)) r
  rw [Fintype.card_fin] at h1
  rw [← h1]
  have h2 := (PiLp.volume_preserving_toLp (Fin ν)).measure_preimage
    (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin ν))) (ε := r)).nullMeasurableSet
  rw [← h2]
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
  simp

end Ball

/-- Sums of squares, through the Gram matrix. -/
lemma sum_sq_mulVec {κ : Type*} [Fintype κ] {ν : ℕ} (C : Matrix κ (Fin ν) ℝ) (y : Fin ν → ℝ) :
    ∑ i, (C.mulVec y) i ^ 2 = y ⬝ᵥ ((C.conjTranspose * C).mulVec y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.vecMul_transpose, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ sq _

/-- Independent integer vectors are independent over `ℝ`. -/
lemma mulVec_injective {ι : Type*} [Fintype ι] {ν : ℕ} (l : Fin ν → ι → ℤ) (hl : LinearIndependent ℤ l)
    (A : ι → ℝ) (hA : ∀ j, 0 < A j) :
    ∀ y, (Matrix.of fun j i ↦ A j * (l i j : ℝ)).mulVec y = 0 → y = 0 := by
  classical
  have hli : LinearIndependent ℝ (fun i ↦ fun j ↦ (l i j : ℝ)) := by
    have h1 : LinearIndependent ℚ (fun i ↦ fun j ↦ (l i j : ℚ)) := by
      rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
      rw [Fintype.linearIndependent_iff] at hl ⊢
      intro c hc i
      refine hl c ?_ i
      funext j
      have h2 := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h2 ⊢
      simp only [zsmul_eq_mul, smul_eq_mul] at h2 ⊢
      exact_mod_cast h2
    -- the Gram matrix over `ℚ` is invertible
    set Gr : Matrix (Fin ν) (Fin ν) ℚ := Matrix.of fun a b ↦ ∑ j, (l a j : ℚ) * l b j with hGr
    have hGr0 : Gr.det ≠ 0 := by
      intro h0
      obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have h2 : ∑ j, (∑ a, y a * (l a j : ℚ)) ^ 2 = 0 := by
        have h3 : ∑ a, y a * (Gr.mulVec y) a = ∑ j, (∑ a, y a * (l a j : ℚ)) ^ 2 := by
          simp only [hGr, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, sq]
          rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ ↦ Finset.univ) (by simp)]
          rw [Finset.sum_comm]
          rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          ring
        rw [← h3, hy]
        simp
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp h2
      refine hy0 (funext fun a ↦ Fintype.linearIndependent_iff.mp h1 y (funext fun j ↦ ?_) a)
      have h5 := pow_eq_zero_iff two_ne_zero |>.mp (h4 j (Finset.mem_univ j))
      simpa [Finset.sum_apply] using h5
    have hGrR : (Gr.map (fun q : ℚ ↦ (q : ℝ))).det ≠ 0 := by
      have h2 : (Gr.map (fun q : ℚ ↦ (q : ℝ))).det = ((Gr.det : ℚ) : ℝ) :=
        (RingHom.map_det (Rat.castHom ℝ) Gr).symm
      rw [h2]
      exact_mod_cast hGr0
    rw [Fintype.linearIndependent_iff]
    intro y hy
    have h2 : (Gr.map (fun q : ℚ ↦ (q : ℝ))).mulVec y = 0 := by
      funext a
      have h3 : ((Gr.map (fun q : ℚ ↦ (q : ℝ))).mulVec y) a =
          ∑ j, (l a j : ℝ) * (∑ c, y c • fun j ↦ (l c j : ℝ)) j := by
        simp only [hGr, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        ring
      rw [h3, hy]
      simp
    have h3 : y = 0 := by
      by_contra hne
      exact hGrR (Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hne, h2⟩)
    intro i
    rw [h3]
    rfl
  intro y hy
  funext i
  refine Fintype.linearIndependent_iff.mp hli y ?_ i
  funext j
  have h1 := congrFun hy j
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, mul_assoc, ← Finset.mul_sum] at h1
  have h2 := (mul_eq_zero.mp h1).resolve_left (hA j).ne'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← h2]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **Short vectors.** -/
theorem exists_short {ι : Type*} [Fintype ι] {ν : ℕ} (hν : 1 ≤ ν) (A : ι → ℝ) (hA : ∀ j, 0 < A j)
    (l : Fin ν → ι → ℤ) (hl : LinearIndependent ℤ l) {Δ : ℝ}
    (hΔ : ∀ J : Fin ν ↪ ι, |((Matrix.det (Matrix.of fun i k ↦ l i (J k)) : ℤ) : ℝ)| * ∏ k, A (J k) ≤ Δ) :
    ∃ Z : Fin ν → ι → ℤ, LinearIndependent ℤ Z ∧ (∀ i, Z i ∈ Submodule.span ℤ (Set.range l)) ∧
      ∏ i, ∑ j, A j * |(Z i j : ℝ)| ≤
        (2 * √(Fintype.card ι : ℝ) / √Real.pi) ^ ν * Real.Gamma ((ν : ℝ) / 2 + 1) *
          √((Fintype.card ι).choose ν) * Δ := by
  classical
  -- the matrix
  set B : Matrix ι (Fin ν) ℝ := Matrix.of fun j i ↦ A j * (l i j : ℝ) with hB
  set N : (Fin ν → ℝ) → ℝ := fun y ↦ √(∑ j, (B.mulVec y) j ^ 2) with hN
  have hN0 : ∀ y, 0 ≤ N y := fun y ↦ Real.sqrt_nonneg _
  have hBinj : ∀ y, B.mulVec y = 0 → y = 0 := mulVec_injective l hl A hA
  -- a square matrix with the same Gram matrix
  obtain ⟨Q, hQ⟩ := exists_root (Matrix.posSemidef_conjTranspose_mul_self B)
  have hsq : ∀ y, ∑ i, (Q.mulVec y) i ^ 2 = ∑ j, (B.mulVec y) j ^ 2 := by
    intro y
    rw [sum_sq_mulVec Q, sum_sq_mulVec B, hQ]
  have hNQ : ∀ y, N y = √(∑ i, (Q.mulVec y) i ^ 2) := fun y ↦ by rw [hsq]
  have hQdet : Q.det ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    refine hy0 (hBinj y ?_)
    have h1 := hsq y
    rw [hy] at h1
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp h1.symm
    funext j
    exact pow_eq_zero_iff two_ne_zero |>.mp (h2 j (Finset.mem_univ j))
  -- the norm properties
  set T : (Fin ν → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap.comp B.mulVecLin
    with hT
  have hNT : ∀ y, N y = ‖T y‖ := fun y ↦ by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  have hTinj : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    refine hBinj y ?_
    exact (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.injective (by rw [map_zero]; exact hy)
  obtain ⟨K, hK, hTK⟩ := T.exists_antilipschitzWith hTinj
  have hbound : ∀ y, ‖y‖ ≤ K * N y := fun y ↦ by
    have h1 := hTK.le_mul_dist y 0
    rw [map_zero, dist_zero_right, dist_zero_right, ← hNT] at h1
    exact h1
  -- the body
  set Bd : Set (Fin ν → ℝ) := {y | N y < 1 / 2} with hBd
  have hBdo : IsOpen Bd := by
    have : Bd = {y | ‖T y‖ < 1 / 2} := by
      ext y
      rw [hBd, Set.mem_ofPred_eq, hNT, Set.mem_ofPred_eq]
    rw [this]
    exact isOpen_lt hTc.norm continuous_const
  have hBdc : Convex ℝ Bd := by
    intro x hx y hy a c ha hc hac
    rw [hBd, Set.mem_ofPred_eq, hNT] at hx hy ⊢
    rw [map_add, map_smul, map_smul]
    have h1 := norm_add_le (a • T x) (c • T y)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc] at h1
    rcases ha.eq_or_lt with h0 | h0
    · have hc1 : c = 1 := by linarith
      rw [← h0, hc1] at h1 ⊢
      linarith
    · have h2 : a * ‖T x‖ < a * (1 / 2) := mul_lt_mul_of_pos_left hx h0
      have h3 : c * ‖T y‖ ≤ c * (1 / 2) := mul_le_mul_of_nonneg_left hy.le hc
      have h4 : a * (1 / 2) + c * (1 / 2) = (1 / 2 : ℝ) := by rw [← add_mul, hac, one_mul]
      linarith
  set Γ := intLattice (Fin ν) with hΓ
  have hg : ∀ t : ℝ, 0 < t → ∀ x ∈ t • Bd, ∀ y ∈ t • Bd, x - y ∈ Γ → N (x - y) < t := by
    rintro t ht _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ -
    rw [hBd, Set.mem_ofPred_eq, hNT] at hx hy
    show N (t • x - t • y) < t
    rw [hNT, ← smul_sub, map_smul, norm_smul, Real.norm_of_nonneg ht.le, map_sub]
    have h1 := norm_sub_le (T x) (T y)
    have h2 : ‖T x - T y‖ < 1 := by linarith
    calc t * ‖T x - T y‖ < t * 1 := mul_lt_mul_of_pos_left h2 ht
      _ = t := mul_one t
  have hgpos : ∀ γ ∈ Γ, γ ≠ 0 → 0 < N γ := by
    intro γ _ hne
    rw [hNT, norm_pos_iff]
    intro h0
    exact hne (LinearMap.ker_eq_bot'.mp hTinj γ h0)
  have hgfin : ∀ R : ℝ, {γ | γ ∈ Γ ∧ N γ ≤ R}.Finite := by
    intro R
    have hf : (Set.univ.pi fun _ : Fin ν ↦
        ((fun z : ℤ ↦ (z : ℝ)) '' Icc (-⌈K * R⌉) ⌈K * R⌉)).Finite :=
      Set.Finite.pi fun _ ↦ (Set.finite_Icc _ _).image _
    refine hf.subset ?_
    rintro γ ⟨hγ, hR⟩ j -
    obtain ⟨z, hz⟩ := hγ j
    refine ⟨z, ?_, hz.symm⟩
    have h1 : |γ j| ≤ K * R := by
      have h2 := (norm_le_pi_norm γ j).trans (hbound γ)
      rw [Real.norm_eq_abs] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hR K.2)
    rw [hz] at h1
    obtain ⟨h2, h3⟩ := abs_le.mp (h1.trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩
  have hfr : finrank ℝ (Fin ν → ℝ) = ν := by simp
  have hk : finrank ℝ (Submodule.span ℝ (Γ : Set (Fin ν → ℝ))) = ν := by
    have htop : Submodule.span ℝ (Γ : Set (Fin ν → ℝ)) = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin ν)).span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Submodule.subset_span fun j ↦ ?_
      rw [Pi.basisFun_apply]
      by_cases h : j = i
      · exact ⟨1, by simp [h]⟩
      · exact ⟨0, by simp [h]⟩
    rw [htop, finrank_top, hfr]
  obtain ⟨m, hm, hmΓ, t₀, ht₀⟩ := SuccMinima.exists_minima volume hBdo hBdc Γ N hg hgpos hgfin hk
  -- the volume of a packing is at most `1`
  have hvol1 : ENNReal.ofReal (∏ i, N (m i)) * volume Bd ≤ 1 := by
    set t := max t₀ 1 with ht
    have ht1 : 1 ≤ t := le_max_right _ _
    obtain ⟨S, hSm, hSB, hSp, hSv⟩ := ht₀ t (le_max_left _ _)
    rw [hfr, Nat.sub_self, pow_zero, mul_one] at hSv
    refine hSv.trans ?_
    have hSb : Bornology.IsBounded S := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨t * (K * (1 / 2)), fun x hx ↦ ?_⟩
      obtain ⟨y, hy, rfl⟩ := hSB hx
      rw [Metric.mem_closedBall, dist_zero_right]
      show ‖t • y‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      refine mul_le_mul_of_nonneg_left ((hbound y).trans ?_) (by linarith)
      exact mul_le_mul_of_nonneg_left (le_of_lt hy) K.2
    obtain ⟨v₀, P, hPS, hPΛ, hcard⟩ := blichfeldt_count Γ le_rfl
      (by rw [AddSubgroup.relIndex_self]; exact one_ne_zero) S hSm hSb
    rw [AddSubgroup.relIndex_self, Nat.cast_one, one_mul] at hcard
    refine hcard.trans ?_
    have h1 : P.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      refine hSp x (hPS hx) y (hPS hy) ?_
      have := Γ.sub_mem (hPΛ x hx) (hPΛ y hy)
      simpa using this
    exact_mod_cast h1
  -- the volume of the body
  set ω : ℝ := √Real.pi ^ ν / Real.Gamma ((ν : ℝ) / 2 + 1) with hω
  have hGam : 0 < Real.Gamma ((ν : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hω0 : 0 < ω := div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _) hGam
  have hvolB : volume Bd = ENNReal.ofReal (|Q.det|⁻¹ * ((1 / 2) ^ ν * ω)) := by
    have h1 : Bd = (Q.mulVecLin) ⁻¹' {u : Fin ν → ℝ | √(∑ i, u i ^ 2) < 1 / 2} := by
      ext y
      rw [hBd, Set.mem_ofPred_eq, hNQ]
      rfl
    have hdet : LinearMap.det Q.mulVecLin = Q.det := Matrix.det_mulVecLin Q
    rw [h1, Measure.addHaar_preimage_linearMap volume (by rw [hdet]; exact hQdet), hdet, volume_euclid hν,
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), abs_inv]
  have hprod : ∏ i, N (m i) ≤ 2 ^ ν * |Q.det| / ω := by
    rw [hvolB, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ hN0 _), ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff zero_le_one] at hvol1
    have hQ0 : 0 < |Q.det| := abs_pos.mpr hQdet
    rw [le_div_iff₀ hω0]
    have h2 : (∏ i, N (m i)) * (|Q.det|⁻¹ * ((1 / 2) ^ ν * ω)) =
        ((∏ i, N (m i)) * ω) / (2 ^ ν * |Q.det|) := by
      rw [one_div, inv_pow]
      field_simp
    rw [h2, div_le_one (by positivity)] at hvol1
    exact hvol1
  have hΔ0 : 0 ≤ Δ ∨ IsEmpty (Fin ν ↪ ι) := by
    rcases isEmpty_or_nonempty (Fin ν ↪ ι) with h | ⟨⟨J⟩⟩
    · exact Or.inr h
    · refine Or.inl (le_trans ?_ (hΔ J))
      exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun k _ ↦ (hA _).le)
  have hQle : |Q.det| ≤ √((Fintype.card ι).choose ν) * Δ := by
    have h1 : Q.det ^ 2 ≤ (Fintype.card ι).choose ν * Δ ^ 2 := by
      have h2 : Q.det ^ 2 = (B.transpose * B).det := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial B, hQ, Matrix.det_mul,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose, sq]
      rw [h2]
      refine det_le B fun J ↦ ?_
      have h3 : B.submatrix J id = Matrix.diagonal (fun k ↦ A (J k)) *
          ((Matrix.of fun i k ↦ l i (J k)).map (fun z : ℤ ↦ (z : ℝ))).transpose := by
        ext k i
        rw [Matrix.diagonal_mul]
        rfl
      have h4 : ((Matrix.of fun i k ↦ l i (J k)).map (fun z : ℤ ↦ (z : ℝ))).det =
          ((Matrix.det (Matrix.of fun i k ↦ l i (J k)) : ℤ) : ℝ) :=
        (RingHom.map_det (Int.castRingHom ℝ) _).symm
      rw [h3, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose, h4, abs_mul,
        abs_of_pos (Finset.prod_pos fun k _ ↦ hA (J k)), mul_comm]
      exact hΔ J
    rcases hΔ0 with hΔ0 | hemp
    · refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact h1
    · exfalso
      have h2 : (Fintype.card ι).choose ν = 0 := by
        rw [Nat.choose_eq_zero_iff]
        by_contra hge
        rw [not_lt] at hge
        have : Nonempty (Fin ν ↪ ι) :=
          Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hge)
        exact (not_isEmpty_of_nonempty (Fin ν ↪ ι)) hemp
      rw [h2, Nat.cast_zero, zero_mul] at h1
      have h3 : 0 < Q.det ^ 2 := by positivity
      linarith
  -- the vectors
  have hmint : ∀ i a, ∃ k : ℤ, m i a = k := fun i ↦ hmΓ i
  choose z hz using hmint
  refine ⟨fun i ↦ ∑ a, z i a • l a, ?_, fun i ↦ ?_, ?_⟩
  · have hzli : LinearIndependent ℤ z := by
      have h1 : LinearIndependent ℤ m := hm.restrict_scalars (by
        intro a b hab
        simpa using hab)
      rw [Fintype.linearIndependent_iff] at h1 ⊢
      intro c hc i
      refine h1 c ?_ i
      funext a
      have h2 := congrFun hc a
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h2 ⊢
      simp only [smul_eq_mul, zsmul_eq_mul, hz] at h2 ⊢
      exact_mod_cast h2
    rw [Fintype.linearIndependent_iff] at hzli ⊢
    intro c hc i
    refine hzli c ?_ i
    have h2 : ∑ a, (∑ i, c i * z i a) • l a = 0 := by
      rw [← hc]
      simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
      exact Finset.sum_comm
    funext a
    have h3 := Fintype.linearIndependent_iff.mp hl _ h2 a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact h3
  · exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · have hl1 : ∀ i, ∑ j, A j * |((∑ a, z i a • l a) j : ℝ)| ≤ √(Fintype.card ι : ℝ) * N (m i) := by
      intro i
      have h1 : ∀ j, A j * |((∑ a, z i a • l a) j : ℝ)| = |(B.mulVec (m i)) j| := by
        intro j
        have h2 : (B.mulVec (m i)) j = A j * (((∑ a, z i a • l a) j : ℤ) : ℝ) := by
          simp only [hB, Matrix.mulVec, dotProduct, Matrix.of_apply, hz, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
        rw [h2, abs_mul, abs_of_pos (hA j)]
      rw [Finset.sum_congr rfl fun j _ ↦ h1 j, hN]
      simp only
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      refine Real.le_sqrt_of_sq_le ?_
      have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j ↦ |(B.mulVec (m i)) j|)
      simp only [sq_abs, Finset.card_univ] at h3
      exact h3
    calc ∏ i, ∑ j, A j * |((∑ a, z i a • l a) j : ℝ)|
        ≤ ∏ i, √(Fintype.card ι : ℝ) * N (m i) :=
          Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA j).le (abs_nonneg _))
            fun i _ ↦ hl1 i
      _ = √(Fintype.card ι : ℝ) ^ ν * ∏ i, N (m i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ √(Fintype.card ι : ℝ) ^ ν * (2 ^ ν * (√((Fintype.card ι).choose ν) * Δ) / ω) := by
          refine mul_le_mul_of_nonneg_left (hprod.trans ?_) (by positivity)
          gcongr
      _ = _ := by
          rw [hω, div_pow, mul_pow]
          have h1 : (√Real.pi) ^ ν ≠ 0 := (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _).ne'
          field_simp

end Matveev.ZeroShort
