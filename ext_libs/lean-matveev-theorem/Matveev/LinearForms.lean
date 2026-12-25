module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Minkowski's theorem on linear forms

If `A` is a real `n × n` matrix with `det A ≠ 0`, `c_i > 0` and `|det A| < ∏ c_i`, then there is
`x ∈ ℤⁿ ∖ 0` with `|(A x)_i| < c_i` for all `i` (`exists_int_vec_lt`).
-/

@[expose] public section

open MeasureTheory Set Module

namespace Matveev

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Minkowski's theorem on linear forms.** -/
theorem exists_int_vec_lt [Nonempty n] (A : Matrix n n ℝ) (hA : A.det ≠ 0) (c : n → ℝ)
    (hc : ∀ i, 0 < c i) (hlt : |A.det| < ∏ i, c i) :
    ∃ x : n → ℤ, x ≠ 0 ∧ ∀ i, |∑ j, A i j * x j| < c i := by
  let b : Basis n ℝ (n → ℝ) := Pi.basisFun ℝ n
  let s : Set (n → ℝ) := Matrix.toLin' A ⁻¹' Set.univ.pi fun i ↦ Ioo (-c i) (c i)
  have hs : ∀ x, x ∈ s ↔ ∀ i, |∑ j, A i j * x j| < c i := fun x ↦ by
    simp [s, Matrix.mulVec, dotProduct, abs_lt, Set.mem_pi]
  have hsymm : ∀ x ∈ s, -x ∈ s := fun x hx ↦ by
    rw [hs] at hx ⊢
    intro i
    have : ∑ j, A i j * (-x) j = -∑ j, A i j * x j := by simp
    rw [this, abs_neg]
    exact hx i
  have hconv : Convex ℝ s :=
    (convex_pi fun i _ ↦ convex_Ioo (-c i) (c i)).linear_preimage (Matrix.toLin' A)
  have hvol : volume s = ENNReal.ofReal (|A.det|⁻¹ * (2 ^ Fintype.card n * ∏ i, c i)) := by
    have hdet : LinearMap.det (Matrix.toLin' A) ≠ 0 := by
      rwa [Matrix.toLin'_apply', Matrix.det_mulVecLin]
    rw [Measure.addHaar_preimage_linearMap _ hdet, Matrix.toLin'_apply', Matrix.det_mulVecLin,
      Real.volume_pi_Ioo,
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by linarith [hc i]),
      ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv]
    congr 2
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  have hF : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.measure_fundamentalDomain b, ZSpan.fundamentalDomain_pi_basisFun]
    have hm : (Pi.basisFun ℝ n).det b = 1 := (Pi.basisFun ℝ n).det_self
    rw [hm]
    simp [Real.volume_pi_Ico]
  have hlt' : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (n → ℝ) < volume s := by
    rw [hF, one_mul, hvol, finrank_fintype_fun_eq_card,
      show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_pow (by norm_num)]
    have hpos : 0 < |A.det| := abs_pos.mpr hA
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
    rw [← div_eq_inv_mul, lt_div_iff₀ hpos]
    exact mul_lt_mul_of_pos_left hlt (by positivity)
  have hcount : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨x, hx0, hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) hsymm hconv hlt'
  have hxL : (x : n → ℝ) ∈ Submodule.span ℤ (Set.range b) := x.2
  rw [b.mem_span_iff_repr_mem ℤ] at hxL
  choose y hy using hxL
  have hxy : (x : n → ℝ) = fun i ↦ (y i : ℝ) := by
    funext i
    have := hy i
    simpa [b] using this.symm
  refine ⟨y, ?_, fun i ↦ ?_⟩
  · rintro rfl
    apply hx0
    ext i
    simp [hxy]
  · have := (hs _).mp hxs i
    rwa [hxy] at this

end Matveev
