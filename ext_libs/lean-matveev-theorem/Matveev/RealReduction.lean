module

public import Matveev.MatveevConstants
public import Matveev.Thm22
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Dropping zero logarithms, and real fields

`matveev_thm22` and `matveev_cor23` ask for nonzero logarithms and, if `σ(K) ⊆ ℝ`, for real ones.
`reduce` removes both conditions. Let `Λ = Σ b_j ℓ_j ≠ 0` with `exp ℓ_j = σ α_j`.

* If `σ(K) ⊄ ℝ`, drop the `j` with `ℓ_j = 0`.
* If `σ(K) ⊆ ℝ`, then `Im ℓ_j ∈ πℤ`. Either `Re Λ = 0`, and then `|Λ| ≥ π`; or `|Λ| ≥ |Re Λ|`, and `Re Λ` is
  the linear form in `Re ℓ_j = log |σ α_j|`, the logarithms of `±α_j`.
-/

@[expose] public section

open NumberField Height Real Finset

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

/-- If `exp z` is real, then `Im z` is an integer multiple of `π`. -/
lemma exists_im_eq {z : ℂ} (h : (Complex.exp z).im = 0) : ∃ k : ℤ, z.im = k * π := by
  rw [Complex.exp_im] at h
  have hs : Real.sin z.im = 0 := by
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (Real.exp_pos _).ne'
    · exact h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  exact ⟨k, hk.symm⟩

/-- See the file docstring. -/
theorem reduce (σ : K →+* ℂ) {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (b : ι → ℤ) (hΛ : ∑ j, (b j : ℂ) * ℓ j ≠ 0) :
    0 < log ‖∑ j, (b j : ℂ) * ℓ j‖ ∨
      ∃ (s : Finset ι) (α' : ι → K) (ℓ' : ι → ℂ),
        (∀ j, Complex.exp (ℓ' j) = σ (α' j)) ∧ (∀ j ∈ s, ℓ' j ≠ 0) ∧
        (chi σ = 1 → ∀ j, (ℓ' j).im = 0) ∧ (∀ j, logHeight₁ (α' j) = logHeight₁ (α j)) ∧
        (∀ j, ‖ℓ' j‖ ≤ ‖ℓ j‖) ∧ ∑ j ∈ s, (b j : ℂ) * ℓ' j ≠ 0 ∧
        ‖∑ j ∈ s, (b j : ℂ) * ℓ' j‖ ≤ ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  classical
  have hdrop : ∀ f : ι → ℂ, ∑ j ∈ univ.filter (fun j ↦ f j ≠ 0), (b j : ℂ) * f j =
      ∑ j, (b j : ℂ) * f j := fun f ↦ by
    refine sum_filter_of_ne fun j _ h h0 ↦ h ?_
    rw [h0, mul_zero]
  rcases chi_eq_one_or_two σ with hχ | hχ
  · -- a real field
    have hσr : ∀ x, (σ x).im = 0 := by
      by_contra h
      rw [chi] at hχ
      simp [h] at hχ
    have hα0 : ∀ j, σ (α j) ≠ 0 := fun j ↦ by rw [← hℓ j]; exact Complex.exp_ne_zero _
    by_cases hre : (∑ j, (b j : ℂ) * ℓ j).re = 0
    · left
      have hk : ∀ j, ∃ k : ℤ, (ℓ j).im = k * π := fun j ↦
        exists_im_eq (by rw [hℓ j]; exact hσr _)
      choose k hk using hk
      have him : (∑ j, (b j : ℂ) * ℓ j).im = ((∑ j, b j * k j : ℤ) : ℝ) * π := by
        rw [Complex.im_sum]
        push_cast
        rw [sum_mul]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, hk j]
        ring
      have hne : (∑ j, b j * k j : ℤ) ≠ 0 := by
        intro h0
        rw [h0, Int.cast_zero, zero_mul] at him
        exact hΛ (Complex.ext hre him)
      have h1 : (1 : ℝ) ≤ |((∑ j, b j * k j : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have hpi : π ≤ ‖∑ j, (b j : ℂ) * ℓ j‖ := by
        refine le_trans ?_ (Complex.abs_im_le_norm _)
        rw [him, abs_mul, abs_of_pos pi_pos]
        exact le_mul_of_one_le_left pi_pos.le h1
      exact log_pos (by have := pi_gt_three; linarith)
    · right
      let α' : ι → K := fun j ↦ if 0 < (σ (α j)).re then α j else -α j
      let ℓ' : ι → ℂ := fun j ↦ (((ℓ j).re : ℝ) : ℂ)
      have hsum : ∑ j, (b j : ℂ) * ℓ' j = (((∑ j, (b j : ℂ) * ℓ j).re : ℝ) : ℂ) := by
        rw [Complex.re_sum]
        push_cast
        refine sum_congr rfl fun j _ ↦ ?_
        rw [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
        push_cast
        rfl
      refine ⟨univ.filter fun j ↦ ℓ' j ≠ 0, α', ℓ', fun j ↦ ?_, fun j hj ↦ (mem_filter.mp hj).2,
        fun _ j ↦ Complex.ofReal_im _, fun j ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
      · -- `exp (Re ℓ) = |σ α| = σ (±α)`
        have hn : Real.exp (ℓ j).re = ‖σ (α j)‖ := by rw [← hℓ j, Complex.norm_exp]
        have hval : σ (α j) = (((σ (α j)).re : ℝ) : ℂ) :=
          Complex.ext (by simp) (by simpa using hσr (α j))
        have hn' : ‖σ (α j)‖ = |(σ (α j)).re| := by
          conv_lhs => rw [hval]
          rw [Complex.norm_real, Real.norm_eq_abs]
        show Complex.exp (((ℓ j).re : ℝ) : ℂ) = σ (if 0 < (σ (α j)).re then α j else -α j)
        rw [← Complex.ofReal_exp, hn, hn']
        split_ifs with h
        · rw [abs_of_pos h, ← hval]
        · rw [abs_of_nonpos (not_lt.mp h), map_neg, Complex.ofReal_neg, ← hval]
      · show logHeight₁ (if 0 < (σ (α j)).re then α j else -α j) = _
        split_ifs
        · rfl
        · exact logHeight₁_neg _
      · show ‖(((ℓ j).re : ℝ) : ℂ)‖ ≤ _
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact Complex.abs_re_le_norm _
      · rw [hdrop, hsum]
        exact_mod_cast hre
      · rw [hdrop, hsum, Complex.norm_real, Real.norm_eq_abs]
        exact Complex.abs_re_le_norm _
  · right
    exact ⟨univ.filter fun j ↦ ℓ j ≠ 0, α, ℓ, hℓ, fun j hj ↦ (mem_filter.mp hj).2,
      fun h ↦ absurd (hχ.symm.trans h) (by norm_num), fun _ ↦ rfl, fun _ ↦ le_rfl,
      by rwa [hdrop], by rw [hdrop]⟩

end Matveev
