module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Matveev.Liouville

/-!
# A lower bound for integer combinations of independent logarithms

This is Baker, *Transcendental Number Theory*, Ch. 2, Lemma 6 (blueprint item B6), with an
explicit constant. Let `σ : K →+* ℂ` and let `ℓᵢ` be logarithms of `σ αᵢ`
(`exp ℓᵢ = σ αᵢ`), linearly independent over `ℚ`. For integers `t ≠ 0` with `|tᵢ| ≤ T`,

`|Σ tᵢ ℓᵢ| ≥ ½ · exp (−(D log 2 + T Σ D h(αᵢ)))`.

Proof: if `|Ω| ≥ 1` this is clear. Otherwise `Ω ≠ 0` by independence, and `Ω ∉ 2πiℤ` since
`|Ω| < 1 < 2π`, so `w = exp Ω − 1 = σ(∏ αᵢ^tᵢ) − 1 ≠ 0`. Liouville (the trivial lower bound)
gives `|w| ≥ exp(−(D log 2 + Σ |tᵢ| D h(αᵢ)))`, and `|exp Ω − 1| ≤ 2|Ω|` for `|Ω| ≤ 1`.
-/

@[expose] public section

open NumberField Height Real

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- `σ (∏ αᵢ^tᵢ) = exp (Σ tᵢ ℓᵢ)` when `exp ℓᵢ = σ αᵢ`. -/
lemma map_prod_zpow_eq_exp {n : ℕ} (σ : K →+* ℂ) (α : Fin n → K) (ℓ : Fin n → ℂ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = σ (α i)) (t : Fin n → ℤ) :
    σ (∏ i, α i ^ t i) = Complex.exp (∑ i, (t i : ℂ) * ℓ i) := by
  rw [map_prod, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_zpow₀, ← hℓ i, Complex.exp_intCast_mul]

/-- An integer combination of `ℚ`-linearly independent numbers with not all coefficients zero
is nonzero. -/
lemma sum_intCast_mul_ne_zero {n : ℕ} {ℓ : Fin n → ℂ} (hind : LinearIndependent ℚ ℓ)
    {t : Fin n → ℤ} (ht : t ≠ 0) : ∑ i, (t i : ℂ) * ℓ i ≠ 0 := by
  intro h0
  have key := Fintype.linearIndependent_iff.mp hind (fun i ↦ (t i : ℚ))
    (by simpa only [Rat.smul_def, Rat.cast_intCast] using h0)
  exact ht (funext fun i ↦ by simpa using key i)

/-- **Baker's Lemma 6**, with an explicit constant: for integers `t ≠ 0` with `|tᵢ| ≤ T`,
`½ · exp (−(D log 2 + T Σ D h(αᵢ))) ≤ |Σ tᵢ ℓᵢ|`. -/
theorem half_mul_exp_le_norm_sum {n : ℕ} (σ : K →+* ℂ) (α : Fin n → K) (ℓ : Fin n → ℂ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = σ (α i)) (hind : LinearIndependent ℚ ℓ)
    {t : Fin n → ℤ} (ht : t ≠ 0) {T : ℕ} (hT : ∀ i, (t i).natAbs ≤ T) :
    1 / 2 * exp (-(Module.finrank ℚ K * log 2 + T * ∑ i, logHeight₁ (α i)))
      ≤ ‖∑ i, (t i : ℂ) * ℓ i‖ := by
  have hΩ := sum_intCast_mul_ne_zero hind ht
  have hB : 0 ≤ (Module.finrank ℚ K : ℝ) * log 2 + T * ∑ i, logHeight₁ (α i) :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg one_le_two))
      (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ zero_le_logHeight₁ _))
  have hexp_le_one := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hB)
  rcases le_or_gt 1 ‖∑ i, (t i : ℂ) * ℓ i‖ with h1 | h1
  · linarith
  -- From now on `|Ω| < 1`.
  have hw : Complex.exp (∑ i, (t i : ℂ) * ℓ i) - 1 ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h)
    rcases eq_or_ne k 0 with rfl | hk0
    · exact hΩ (by simpa using hk)
    · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have hnorm : ‖(k : ℂ) * (2 * π * Complex.I)‖ = |(k : ℝ)| * (2 * π) := by
        simp [Complex.norm_I, abs_of_pos pi_pos]
      have : 2 * π ≤ ‖∑ i, (t i : ℂ) * ℓ i‖ := by
        rw [hk, hnorm]
        nlinarith [pi_pos]
      linarith [two_le_pi]
  -- Liouville: `|w| ≥ exp (−(D log 2 + Σ |tᵢ| D h(αᵢ)))`.
  have hL := trivial_lower_bound σ Finset.univ α t
  rw [map_prod_zpow_eq_exp σ α ℓ hℓ t] at hL
  have hsum : ∑ i, ((t i).natAbs : ℝ) * logHeight₁ (α i) ≤ T * ∑ i, logHeight₁ (α i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (by exact_mod_cast hT i) (zero_le_logHeight₁ _)
  have hlow : exp (-(Module.finrank ℚ K * log 2 + T * ∑ i, logHeight₁ (α i)))
      ≤ ‖Complex.exp (∑ i, (t i : ℂ) * ℓ i) - 1‖ :=
    (le_log_iff_exp_le (norm_pos_iff.mpr hw)).mp (by linarith)
  have hup := Complex.norm_exp_sub_one_le h1.le
  linarith

end Matveev
