module

public import Matveev.ConstBounds

/-!
# Monotonicity of the constants of Theorem 2.1 in `χ` and `D`

Blueprint M6c7b3: `C(n, 1) ≤ C(n, 2)` (`Cn_one_le_two`), `χ` of a restriction (`chi_comp_le`),
`C₀` and `W₀` increasing in `D` (`C0_mono_D`, `W0_mono_D`), `C₀ > 0` (`C0_pos'`).
-/

@[expose] public section

open Real

namespace Matveev

lemma Cn_one_le_two (n : ℕ) (hn : 2 ≤ n) : Cn n 1 ≤ Cn n 2 := by
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have he := exp_one_gt_d9
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  set P := 16 / (n.factorial : ℝ) * exp 1 ^ n * ((n : ℝ) + 2) * (4 * ((n : ℝ) + 1)) ^ (n + 1)
    with hP
  have hP0 : 0 ≤ P := by positivity
  have e1 : Cn n 1 = P * ((2 * n + 3) * (exp 1 * n / 2)) := by
    unfold Cn; rw [hP]; push_cast; ring
  have e2 : Cn n 2 = P * ((1 / 2) * (2 * n + 5) * (exp 1 * n / 2) ^ 2) := by
    unfold Cn; rw [hP]; push_cast; ring
  rw [e1, e2]
  apply mul_le_mul_of_nonneg_left _ hP0
  set y := exp 1 * n / 2 with hy
  have hy2 : 2 ≤ y := by rw [hy]; nlinarith
  have h3 : 0 ≤ (1 / 2) * (2 * (n : ℝ) + 5) * y - (2 * n + 3) := by nlinarith
  have h4 := mul_nonneg (show (0 : ℝ) ≤ y by linarith) h3
  nlinarith

lemma Cn_chi_mono {n χ χ' : ℕ} (hn : 2 ≤ n) (hχ : χ = 1 ∨ χ = 2) (hχ' : χ' = 1 ∨ χ' = 2)
    (h : χ' ≤ χ) : Cn n χ' ≤ Cn n χ := by
  rcases hχ with rfl | rfl <;> rcases hχ' with rfl | rfl
  · exact le_rfl
  · omega
  · exact Cn_one_le_two n hn
  · exact le_rfl

lemma chi_comp_le {K : Type*} [Field K] (σ : K →+* ℂ) {E : Type*} [Field E] (f : E →+* K) :
    chi (σ.comp f) ≤ chi σ := by
  unfold chi
  by_cases h2 : ∀ x, (σ x).im = 0
  · have h1 : ∀ x, ((σ.comp f) x).im = 0 := fun x ↦ h2 (f x)
    simp only [h1, h2, implies_true, ↓reduceIte, le_refl]
  · simp only [h2, ↓reduceIte]
    split_ifs <;> omega

lemma C0_mono_D {n : ℕ} (hn : 1 ≤ n) {D D' : ℝ} (hD : 1 ≤ D) (hDD : D ≤ D') :
    C0 n D ≤ C0 n D' := by
  unfold C0
  have hD0 : 0 < D := by linarith
  have hl : 0 < log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp]; have := log_nonneg hD; linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  apply log_le_log (by positivity)
  have hl' : log (exp 1 * D) ≤ log (exp 1 * D') :=
    log_le_log (by positivity) (by nlinarith [exp_pos 1])
  gcongr

lemma W0_mono_D {B D D' : ℝ} (hB : 0 < B) (hD : 1 ≤ D) (hDD : D ≤ D') : W0 B D ≤ W0 B D' := by
  unfold W0
  have hD0 : 0 < D := by linarith
  have hl : 0 < log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp]; have := log_nonneg hD; linarith
  apply log_le_log (by positivity)
  have hl' : log (exp 1 * D) ≤ log (exp 1 * D') :=
    log_le_log (by positivity) (by nlinarith [exp_pos 1])
  have : 0 < D' := by linarith
  gcongr

lemma C0_pos' {n : ℕ} (hn : 1 ≤ n) {D : ℝ} (hD : 1 ≤ D) : 0 < C0 n D := by
  unfold C0
  have hD0 : 0 < D := by linarith
  have hl : 1 ≤ log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp]; have := log_nonneg hD; linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply log_pos
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (5.5 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have h2 : (1 : ℝ) ≤ D ^ 2 := one_le_pow₀ hD
  have h3 : (1 : ℝ) < exp (4.4 * n + 7) := one_lt_exp_iff.mpr (by positivity)
  calc (1 : ℝ) < exp (4.4 * n + 7) * 1 * 1 * 1 := by linarith
    _ ≤ _ := by gcongr

end Matveev
