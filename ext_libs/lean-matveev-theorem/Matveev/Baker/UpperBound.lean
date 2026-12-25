module

public import Matveev.Baker.QFormula

/-!
# Size of Baker's auxiliary function

Blueprint B3a (Baker, Ch. 2, Lemma 3, first assertion), explicit form. On the disc `|z| ≤ R`,

`|f_{m₀, m}(z)| ≤ Σ_{j ∈ S} |p(j)| · Q̄_j(R) · |P_j| · e^{R |W_j|}`,

where `Q̄_j(R) = Σ_{μ ≤ m₀} C(m₀, μ) j₀^{(μ)} |c_j|^{m₀−μ} R^{j₀−μ}` majorizes `|Q_{c_j, j₀, m₀}|`
on that disc (`norm_eval_Q_le`). This supplies the bound `M` in `vanishes_step`.
-/

@[expose] public section

open Polynomial

namespace Matveev.Baker

/-- `|Q_{c,k,m}(x)| ≤ Σ_{μ ≤ m} C(m,μ) k^{(μ)} |c|^{m−μ} R^{k−μ}` for `|x| ≤ R`. -/
theorem norm_eval_Q_le (c x : ℂ) (k m : ℕ) {R : ℝ} (hx : ‖x‖ ≤ R) :
    ‖(Q c k m).eval x‖ ≤ ∑ μ ∈ Finset.range (m + 1),
      ((m.choose μ * k.descFactorial μ : ℕ) : ℝ) * ‖c‖ ^ (m - μ) * R ^ (k - μ) := by
  rw [eval_Q]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
  gcongr

namespace Data

variable {N : ℕ} (D : Data N) (S : Finset (Idx N)) (p : Idx N → ℂ)

/-- **Baker's Lemma 3, size part, explicit form.** For `|z| ≤ R`,
`|f_{m₀, m}(z)| ≤ Σ_j |p(j)| · Q̄_j(R) · |P_j| · e^{R |W_j|}`. -/
theorem norm_f_le (m₀ : ℕ) (m : Fin N → ℕ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖D.f S p m₀ m z‖ ≤ ∑ j ∈ S, ‖p j‖ *
      (∑ μ ∈ Finset.range (m₀ + 1),
        ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ)) *
      ‖D.P j m‖ * Real.exp (R * ‖D.W j‖) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [term, norm_mul, norm_mul, norm_mul, ← mul_assoc, ← mul_assoc]
  have hexp : ‖Complex.exp (z * D.W j)‖ ≤ Real.exp (R * ‖D.W j‖) :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (by
      rw [norm_mul]; gcongr))
  have hQ := norm_eval_Q_le (D.c j) z j.1 m₀ hz
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hz
  gcongr

end Data

end Matveev.Baker
