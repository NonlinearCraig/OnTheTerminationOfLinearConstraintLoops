module

public import Matveev.Cor23Numerics
public import Matveev.Liouville
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Liouville's inequality for linear forms in logarithms, and product bounds

Shared by the deductions of Theorem 2.2 and Corollary 2.3 (blueprint M6b):
`liouville_form` (`ln |Λ| ≥ −(D + 1) ln 2 − Σ |b_j| A_j`), and bounds for `Ω = ∏ A_j` when all
`A_j ≥ 0.16` (`A_mul_le_prod`, `sum_le_prod`).
-/

@[expose] public section

open NumberField Height Real Finset

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

lemma pow_card_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ s, c ≤ f x) : c ^ s.card ≤ ∏ x ∈ s, f x := by
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ ↦ hc) h

lemma log_exp_one_mul {x : ℝ} (hx : 0 < x) : log (exp 1 * x) = 1 + log x := by
  rw [log_mul (exp_pos 1).ne' hx.ne', log_exp]

/-- **Liouville for a linear form in logarithms**: `ln |Λ| ≥ −(D + 1) ln 2 − Σ |b_j| A_j`. -/
theorem liouville_form (σ : K →+* ℂ) {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (b : ι → ℤ) (A : ι → ℝ)
    (hA : ∀ j, logHeight₁ (α j) ≤ A j) (hΛ : ∑ j, (b j : ℂ) * ℓ j ≠ 0) :
    -(((Module.finrank ℚ K : ℝ) + 1) * log 2 + ∑ j, |(b j : ℝ)| * A j)
      ≤ log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  classical
  set Λ := ∑ j, (b j : ℂ) * ℓ j with hΛdef
  have hA0 : ∀ j, 0 ≤ A j := fun j ↦ (zero_le_logHeight₁ _).trans (hA j)
  have hS0 : 0 ≤ ∑ j, |(b j : ℝ)| * A j := sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hA0 j)
  have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hD0 : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  have hDl : 0 ≤ (Module.finrank ℚ K : ℝ) * log 2 := mul_nonneg hD0 hl2.le
  by_cases hbig : 1 / 2 ≤ ‖Λ‖
  · have h := log_le_log (by norm_num) hbig
    rw [one_div, log_inv] at h
    nlinarith
  push Not at hbig
  have hexp : Complex.exp Λ = σ (∏ j, α j ^ b j) := by
    rw [hΛdef, Complex.exp_sum, map_prod]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [Complex.exp_intCast_mul, hℓ j, map_zpow₀]
  have hne : Complex.exp Λ ≠ 1 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
    have hk0 : k ≠ 0 := by rintro rfl; apply hΛ; rw [hk]; simp
    have : 2 * π ≤ ‖Λ‖ := by
      rw [hk, norm_mul, Complex.norm_intCast]
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have h2 : ‖2 * (π : ℂ) * Complex.I‖ = 2 * π := by
        rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos pi_pos, Complex.norm_ofNat, mul_one]
      rw [h2]; nlinarith [pi_pos]
    have := pi_gt_three
    linarith
  have hle : ‖Complex.exp Λ - 1‖ ≤ 2 * ‖Λ‖ := Complex.norm_exp_sub_one_le (by linarith)
  have hpos : 0 < ‖Complex.exp Λ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have htriv := trivial_lower_bound σ (univ : Finset ι) α b
  rw [← hexp] at htriv
  have hsum : ∑ j, ((b j).natAbs : ℝ) * logHeight₁ (α j) ≤ ∑ j, |(b j : ℝ)| * A j :=
    sum_le_sum fun j _ ↦ by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (hA j) (abs_nonneg _)
  have hlog : log ‖Complex.exp Λ - 1‖ ≤ log 2 + log ‖Λ‖ := by
    rw [← log_mul (by norm_num) (norm_pos_iff.mpr hΛ).ne']
    exact log_le_log hpos hle
  linarith

/-- `A_j · 0.16^{n−1} ≤ Ω` when all `A ≥ 0.16`. -/
lemma A_mul_le_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → ℝ) (hA : ∀ j, 0.16 ≤ A j)
    (j : ι) : A j * 0.16 ^ (Fintype.card ι - 1) ≤ ∏ i, A i := by
  rw [← mul_prod_erase univ A (mem_univ j)]
  have hA0 : 0 ≤ A j := (by norm_num : (0 : ℝ) ≤ 0.16).trans (hA j)
  refine mul_le_mul_of_nonneg_left ?_ hA0
  have := pow_card_le_prod_real (univ.erase j) A (by norm_num) (fun i _ ↦ hA i)
  rwa [card_erase_of_mem (mem_univ j), card_univ] at this

/-- `Σ A_j ≤ n 6.25^n Ω` when all `A ≥ 0.16`. -/
lemma sum_le_prod {ι : Type*} [Fintype ι] (A : ι → ℝ) (hA : ∀ j, 0.16 ≤ A j) :
    ∑ j, A j ≤ Fintype.card ι * 6.25 ^ Fintype.card ι * ∏ i, A i := by
  classical
  have hP0 : 0 ≤ ∏ i, A i := prod_nonneg fun i _ ↦ (by norm_num : (0 : ℝ) ≤ 0.16).trans (hA i)
  have h1 : ∀ j, A j ≤ 6.25 ^ Fintype.card ι * ∏ i, A i := by
    intro j
    have h := A_mul_le_prod A hA j
    have hc : (0.16 : ℝ) ^ (Fintype.card ι - 1) * 6.25 ^ (Fintype.card ι - 1) = 1 := by
      rw [← mul_pow]; norm_num
    have h625 : (6.25 : ℝ) ^ (Fintype.card ι - 1) ≤ 6.25 ^ Fintype.card ι :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    calc A j = A j * 0.16 ^ (Fintype.card ι - 1) * 6.25 ^ (Fintype.card ι - 1) := by
          rw [mul_assoc, hc, mul_one]
      _ ≤ (∏ i, A i) * 6.25 ^ (Fintype.card ι - 1) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ (∏ i, A i) * 6.25 ^ Fintype.card ι := mul_le_mul_of_nonneg_left h625 hP0
      _ = _ := by ring
  calc ∑ j, A j ≤ ∑ _j : ι, 6.25 ^ Fintype.card ι * ∏ i, A i := sum_le_sum fun j _ ↦ h1 j
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

end Matveev
