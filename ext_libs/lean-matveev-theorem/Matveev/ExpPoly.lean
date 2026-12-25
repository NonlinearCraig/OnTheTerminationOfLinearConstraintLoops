module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential polynomials

Functions `z ↦ Σᵢ aᵢ z^{kᵢ} exp(wᵢ z)`, the shape of every auxiliary function in Baker's method
(roadmap M2.2; blueprint B3a). We record that they are entire, and give the trivial size bound
`|F(z)| ≤ Σ |aᵢ| |z|^{kᵢ} exp(|wᵢ| |z|)`. We also give the Cauchy estimate for derivatives of
entire functions in the form used by Baker's Lemma 5.
-/

@[expose] public section

open Metric

namespace Matveev

variable {ι : Type*}

/-- The exponential polynomial `z ↦ Σ_{i ∈ s} aᵢ z^{kᵢ} exp(wᵢ z)`. -/
noncomputable def expPoly (s : Finset ι) (a : ι → ℂ) (k : ι → ℕ) (w : ι → ℂ) : ℂ → ℂ :=
  fun z ↦ ∑ i ∈ s, a i * z ^ k i * Complex.exp (w i * z)

variable (s : Finset ι) (a : ι → ℂ) (k : ι → ℕ) (w : ι → ℂ)

lemma expPoly_apply (z : ℂ) :
    expPoly s a k w z = ∑ i ∈ s, a i * z ^ k i * Complex.exp (w i * z) := rfl

theorem differentiable_expPoly : Differentiable ℂ (expPoly s a k w) :=
  Differentiable.fun_sum fun _i _ ↦
    ((differentiable_const _).mul (differentiable_id.pow _)).mul
      ((differentiable_const _).mul differentiable_id).cexp

theorem analyticOnNhd_expPoly (U : Set ℂ) : AnalyticOnNhd ℂ (expPoly s a k w) U :=
  fun z _ ↦ (differentiable_expPoly s a k w).analyticAt z

/-- The trivial size bound for an exponential polynomial. -/
theorem norm_expPoly_le (z : ℂ) :
    ‖expPoly s a k w z‖ ≤ ∑ i ∈ s, ‖a i‖ * ‖z‖ ^ k i * Real.exp (‖w i‖ * ‖z‖) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp]
  gcongr
  exact (Complex.re_le_norm _).trans_eq (norm_mul _ _)

/-- The trivial size bound, uniformly on the disc `|z| ≤ R`. -/
theorem norm_expPoly_le_of_norm_le {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖expPoly s a k w z‖ ≤ ∑ i ∈ s, ‖a i‖ * R ^ k i * Real.exp (‖w i‖ * R) := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  refine (norm_expPoly_le s a k w z).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  gcongr

/-- **Cauchy's estimate** for an entire function: if `|f| ≤ C` on the circle `|z − c| = R`,
then `|f⁽ⁿ⁾(c)| ≤ n! C / Rⁿ`. -/
theorem norm_iteratedDeriv_le_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ)
    {c : ℂ} {R C : ℝ} (hR : 0 < R) (hC : ∀ z ∈ sphere c R, ‖f z‖ ≤ C) :
    ‖iteratedDeriv n f c‖ ≤ n.factorial * C / R ^ n :=
  Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hf.diffContOnCl hC

end Matveev
