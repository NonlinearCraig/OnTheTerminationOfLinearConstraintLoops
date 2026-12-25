module

public import Mathlib.NumberTheory.NumberField.House
public import Matveev.Liouville

/-!
# Size of algebraic numbers versus height

Upper bounds for the absolute values of the conjugates of `x ∈ K` (in particular for the
*house* `⌈x⌉ = max_σ |σ x|`, the measure of size used by Mathlib's Siegel lemma
`NumberField.exists_ne_zero_int_vec_house_le`) in terms of the multiplicative height
`H(x) = exp (D h(x))`.
-/

@[expose] public section

open NumberField Height Real

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

/-- Every conjugate of `x` is bounded by the multiplicative height: `|σ x| ≤ H(x)`. -/
theorem norm_le_mulHeight₁ (σ : K →+* ℂ) (x : K) : ‖σ x‖ ≤ mulHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, norm_zero]
    exact (mulHeight₁_pos 0).le
  have hpos : 0 < ‖σ x‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hx)
  have h := log_norm_le_logHeight₁ σ x
  rw [logHeight₁_eq_log_mulHeight₁] at h
  exact (log_le_log_iff hpos (mulHeight₁_pos x)).mp h

/-- The house is bounded by the multiplicative height: `⌈x⌉ ≤ H(x)`. -/
theorem house_le_mulHeight₁ (x : K) : house x ≤ mulHeight₁ x := by
  obtain ⟨φ, -, hφ⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : K →+* ℂ ↦ ‖φ x‖₊)
  rw [house_eq_sup', hφ, coe_nnNorm]
  exact norm_le_mulHeight₁ φ x

/-- Logarithmic form: `log ⌈x⌉ ≤ D h(x)`. -/
theorem log_house_le_logHeight₁ (x : K) : log (house x) ≤ logHeight₁ x := by
  rcases (house_nonneg x).eq_or_lt with h | h
  · rw [← h, log_zero]
    exact zero_le_logHeight₁ x
  · rw [logHeight₁_eq_log_mulHeight₁]
    exact log_le_log h (house_le_mulHeight₁ x)

/-- Powers: `|σ (x^k)| ≤ H(x)^|k|` for `k ∈ ℤ`. -/
theorem norm_zpow_le_mulHeight₁_pow (σ : K →+* ℂ) (x : K) (k : ℤ) :
    ‖σ (x ^ k)‖ ≤ mulHeight₁ x ^ k.natAbs := by
  rw [← mulHeight₁_zpow]
  exact norm_le_mulHeight₁ σ (x ^ k)

end Matveev
