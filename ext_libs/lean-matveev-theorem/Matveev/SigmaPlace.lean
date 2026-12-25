module

public import Matveev.PlaceBounds

/-!
# The place of `σ` ([M] (17.3)–(17.5))

Blueprint M6c4e, item 7a. For `z ∈ ℤ`, `σ(Φ_s(z, m̃)) = strue(z)` (`sigma_phiS`), and
`e^{z v_s·ℓ}strue(z) = f_s(z) + Δ₀(z)` with `Δ₀ = e^{z v_s·ℓ}(strue − Ψ_s)(z)`, the substitution
error at `z`. Since `|e^{−z v_s·ℓ}| = e^{−z Σ_j v_{s,j} ln|σα_j|} ≤ e^{expB(v_σ)}`:

`|σΦ_s(z, m̃)| ≤ e^{expB(v_σ)} (|f_s(z)| + |Δ₀(z)|)`  (`norm_sigma_phiS_le`),

and `|Δ₀(z)| ≤ |e^{z v_s·ℓ}| (Σ_u |σp_u|q_u⁻¹) c errX(z)` for `|z| ≤ R_{s,ν}` (`norm_delta0_le`).
The factor `e^{−z v_s·ℓ}` is the one that cancels against the `v_s` terms at the other places.
-/

@[expose] public section

open Real Finset Height AdmissibleAbsValues NumberField

namespace Matveev

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

/-- The substitution error at `z`: `Δ₀ = e^{z v_s·ℓ}(strue − Ψ_s)(z)`. -/
noncomputable def delta0 (A : AuxSetup K ι) (s : ℕ) (m : ι → ℕ) (z : ℂ) : ℂ :=
  Complex.exp (A.dot (A.vs s) * z) * (A.strue s m z - A.psi s m z)

lemma exp_strue_eq (A : AuxSetup K ι) (s : ℕ) (m : ι → ℕ) (z : ℂ) :
    Complex.exp (A.dot (A.vs s) * z) * A.strue s m z = A.fS s m z + A.delta0 s m z := by
  unfold fS delta0; ring

/-- `Re ℓ_j = ln|σα_j|`. -/
lemma re_ℓ (A : AuxSetup K ι) (j : ι) : (A.ℓ j).re = log ‖A.σ (A.α j)‖ := by
  rw [← A.hℓ j, Complex.norm_exp, Real.log_exp]

/-- `|e^{−z v_s·ℓ}| ≤ e^{expB(v_σ)}` for `z ∈ ℤ`. -/
lemma Hyp.norm_exp_neg_le (hA : A.Hyp a) (s : ℕ) (z : ℤ) :
    ‖Complex.exp (-(A.dot (A.vs s) * z))‖ ≤ exp (A.expB a s z (place A.σ)) := by
  rw [Complex.norm_exp]
  refine exp_le_exp.mpr ?_
  have hre : (-(A.dot (A.vs s) * z)).re = ∑ j, (-((z : ℝ) * A.vs s j)) * log ‖A.σ (A.α j)‖ := by
    unfold dot
    rw [Complex.neg_re, sum_mul, Complex.re_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    have : ((A.vs s j : ℂ) * A.ℓ j * (z : ℂ)).re = A.vs s j * (z : ℝ) * (A.ℓ j).re := by
      simp [Complex.mul_re]; ring
    rw [this, re_ℓ]; ring
  rw [hre]
  unfold expB
  simp only [place_apply]
  have h0 : 0 ≤ ∑ j, |(z : ℝ)| * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / (2 * a j))) *
      |log ‖A.σ (A.α j)‖| := by
    refine sum_nonneg fun j _ ↦ ?_
    have := A.hP.L_nonneg; have := hA.ha j; positivity
  linarith

/-- **The place of `σ`**: `|σΦ_s(z, m̃)| ≤ e^{expB(v_σ)}(|f_s(z)| + |Δ₀(z)|)`. -/
theorem Hyp.norm_sigma_phiS_le (hA : A.Hyp a) (s : ℕ) (z : ℤ) (m : ι → ℕ) :
    ‖A.σ (A.phiS s z m)‖ ≤
      exp (A.expB a s z (place A.σ)) * (‖A.fS s m z‖ + ‖A.delta0 s m z‖) := by
  rw [sigma_phiS]
  have e : A.strue s m z =
      Complex.exp (-(A.dot (A.vs s) * z)) * (A.fS s m z + A.delta0 s m z) := by
    rw [← exp_strue_eq, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      one_mul]
  rw [e, norm_mul]
  exact mul_le_mul (hA.norm_exp_neg_le s z) (norm_add_le _ _) (norm_nonneg _) (exp_pos _).le

/-- `strue − Ψ_s = Σ_u K_u Δ^{[m₀]}(cz)(e^{zλ·ℓ} − e^{zβ})`. -/
lemma strue_sub_psi (A : AuxSetup K ι) (s : ℕ) (m : ι → ℕ) (z : ℂ) :
    A.strue s m z - A.psi s m z = ∑ u, A.Kc s m u *
      (A.qpol m u).eval ((2 : ℂ) ^ (A.P.S - s) * z) *
      (Complex.exp (z * A.dot (A.lam s u.2)) - Complex.exp (z * A.beta (A.lam s u.2))) := by
  unfold strue psi
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [term_eq, term_eq]; ring

/-- **The substitution error at `z`**:
`|Δ₀(z)| ≤ |e^{z v_s·ℓ}|(Σ_u |σp_u|q_u⁻¹) c errX(z)` for `|z| ≤ R_{s,ν}`. -/
theorem Hyp.norm_delta0_le (hA : A.Hyp a) {s : ℕ} {ρ : ℝ} (hρ : A.P.PolyOK s ρ)
    (m : ι → ℕ) (hm : ∑ j, m j ≤ A.P.M0) (z : ℝ) (hz : |z| ≤ ρ) :
    ‖A.delta0 s m z‖ ≤ ‖Complex.exp (A.dot (A.vs s) * z)‖ *
      ((∑ u, ‖A.σ (A.p u)‖ * (A.P.qw u)⁻¹) * A.cTerm * A.errX a s z) := by
  have hzc : ‖(z : ℂ)‖ ≤ ρ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hz
  unfold delta0
  rw [norm_mul, strue_sub_psi]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun u _ ↦ ?_
  have hD := hA.norm_diff_le s u.2 z
  rw [norm_sub_rev, mul_comm (A.beta _)] at hD
  rw [norm_mul, norm_mul]
  exact mul_le_mul (hA.norm_Kc_qpol_le hρ m hm u z hzc) hD (norm_nonneg _)
    (by have := A.cTerm_pos; have := exp_pos (A.P.C0N * ((A.P.L0 : ℝ) - (u.1 : ℕ)));
        unfold MData.qw; positivity)

end AuxSetup

end Matveev
