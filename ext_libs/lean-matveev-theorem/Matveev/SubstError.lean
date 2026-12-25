module

public import Matveev.AuxFunctions

/-!
# The error of the substitution (9.4) ([M] (17.4))

Blueprint M6c4e, item 1. Replacing `e^{xλ·ℓ}` by `e^{xβ(λ)}`, with
`β(λ) = λ·ℓ − λ_{j₀}Λ/b_{j₀}`, multiplies by `e^{w}`, `w = −xλ_{j₀}Λ/b_{j₀}`. So

`|e^{xβ(λ)} − e^{xλ·ℓ}| = |e^{xλ·ℓ}||e^{w} − 1| ≤ |e^{xλ·ℓ}| |w| e^{|w|}`,

and `|e^{w} − 1| ≤ 1.1|w|` for `|w| ≤ 0.09`.
-/

@[expose] public section

open Finset

namespace Matveev

/-- `|e^w − 1| ≤ |w|e^{|w|}`. -/
lemma norm_exp_sub_one_le_mul_exp (w : ℂ) : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp w 1

/-- `|e^w − 1| ≤ 1.1|w|` for `|w| ≤ 0.09`. -/
lemma norm_exp_sub_one_le_of_small {w : ℂ} (hw : ‖w‖ ≤ 0.09) :
    ‖Complex.exp w - 1‖ ≤ 1.1 * ‖w‖ := by
  have h1 : Real.exp ‖w‖ ≤ 1.1 := by
    have h := Real.exp_bound_div_one_sub_of_interval (norm_nonneg w) (by linarith)
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := norm_exp_sub_one_le_mul_exp w
    _ ≤ ‖w‖ * 1.1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg w)
    _ = 1.1 * ‖w‖ := mul_comm _ _

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (A : AuxSetup K ι)

/-- The substitution error `w = −xλ_{j₀}Λ/b_{j₀}`. -/
noncomputable def substW (t : ι → ℝ) (x : ℂ) : ℂ := -(x * ((t A.j₀ : ℂ) * A.Lam / A.b A.j₀))

/-- `e^{xβ(λ)} = e^{xλ·ℓ}e^{w}`. -/
lemma exp_beta_eq (t : ι → ℝ) (x : ℂ) :
    Complex.exp (x * A.beta t) = Complex.exp (x * A.dot t) * Complex.exp (A.substW t x) := by
  rw [← Complex.exp_add]
  congr 1
  simp only [beta, beta.j₀, substW]
  ring

/-- **(17.4)**: `|e^{xβ(λ)} − e^{xλ·ℓ}| ≤ |e^{xλ·ℓ}| |w| e^{|w|}`. -/
theorem norm_exp_beta_sub_le (t : ι → ℝ) (x : ℂ) :
    ‖Complex.exp (x * A.beta t) - Complex.exp (x * A.dot t)‖ ≤
      ‖Complex.exp (x * A.dot t)‖ * (‖A.substW t x‖ * Real.exp ‖A.substW t x‖) := by
  rw [A.exp_beta_eq, ← mul_sub_one, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_exp_sub_one_le_mul_exp _) (norm_nonneg _)

/-- **(17.4)**, small form: `≤ 1.1|e^{xλ·ℓ}||w|` when `|w| ≤ 0.09`. -/
theorem norm_exp_beta_sub_le_of_small (t : ι → ℝ) (x : ℂ) (hw : ‖A.substW t x‖ ≤ 0.09) :
    ‖Complex.exp (x * A.beta t) - Complex.exp (x * A.dot t)‖ ≤
      1.1 * ‖Complex.exp (x * A.dot t)‖ * ‖A.substW t x‖ := by
  rw [A.exp_beta_eq, ← mul_sub_one, norm_mul, mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (norm_exp_sub_one_le_of_small hw) (norm_nonneg _)

/-- `|w| = |x||λ_{j₀}||Λ|/|b_{j₀}|`. -/
lemma norm_substW (t : ι → ℝ) (x : ℂ) :
    ‖A.substW t x‖ = ‖x‖ * |t A.j₀| * ‖A.Lam‖ / |(A.b A.j₀ : ℝ)| := by
  simp only [substW, norm_neg, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
  rw [Complex.norm_intCast]
  ring

end AuxSetup

end Matveev
