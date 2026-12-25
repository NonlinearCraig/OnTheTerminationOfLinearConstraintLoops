module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Liouville's inequality and the trivial lower bound

For a nonzero `x` in a number field `K` and any complex embedding `σ`,
`log |σ x| ≥ − D h(x)` (`Height.logHeight₁ x = D h(x)`).

Applied to `Λ = α₁^b₁ ⋯ αₙ^bₙ − 1` this gives the *trivial* lower bound
`log |Λ| ≥ − D log 2 − Σ |bᵢ| D h(αᵢ)`, which is linear in `B = max |bᵢ|`.
Matveev's theorem improves the dependence on `B` to `log B`.
-/

@[expose] public section

open NumberField Height Real

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

/-- The logarithm of `|σ x|` is at most the (relative) logarithmic height of `x`. -/
theorem log_norm_le_logHeight₁ (σ : K →+* ℂ) (x : K) : log ‖σ x‖ ≤ logHeight₁ x := by
  set w := InfinitePlace.mk σ
  have hw : w x = ‖σ x‖ := InfinitePlace.apply σ x
  calc log ‖σ x‖ ≤ log⁺ (w x) := by rw [← hw]; exact le_max_right _ _
    _ ≤ w.mult * log⁺ (w x) := le_mul_of_one_le_left posLog_nonneg InfinitePlace.one_le_mult
    _ ≤ ∑ v : InfinitePlace K, v.mult * log⁺ (v x) :=
        Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * log⁺ (v x))
          (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
    _ ≤ (∑ v : InfinitePlace K, v.mult * log⁺ (v x)) + ∑ᶠ v : FinitePlace K, log⁺ (v x) :=
        le_add_of_nonneg_right (finsum_nonneg fun _ ↦ posLog_nonneg)
    _ = logHeight₁ x := (NumberField.logHeight₁_eq x).symm

/-- **Liouville's inequality.** For `x ∈ K` and a complex embedding `σ`,
`− D h(x) ≤ log |σ x|`. (Meaningful for `x ≠ 0`; for `x = 0` both sides are `0`
because of the junk value `log 0 = 0`.) -/
theorem neg_logHeight₁_le_log_norm (σ : K →+* ℂ) (x : K) :
    -logHeight₁ x ≤ log ‖σ x‖ := by
  have h := log_norm_le_logHeight₁ σ x⁻¹
  rw [map_inv₀, norm_inv, log_inv, logHeight₁_inv] at h
  linarith

/-- The height of `∏ αᵢ^bᵢ` is at most `Σ |bᵢ| D h(αᵢ)`. -/
theorem logHeight₁_prod_zpow_le {ι : Type*} (s : Finset ι) (α : ι → K) (b : ι → ℤ) :
    logHeight₁ (∏ i ∈ s, α i ^ b i) ≤ ∑ i ∈ s, (b i).natAbs * logHeight₁ (α i) := by
  refine (logHeight₁_prod_le s _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ ↦ logHeight₁_zpow (α i) (b i)

/-- **The trivial lower bound** for `Λ = ∏ αᵢ^bᵢ − 1`, obtained from Liouville's inequality:
`log |Λ| ≥ − D log 2 − Σ |bᵢ| D h(αᵢ)`.
(No hypothesis `Λ ≠ 0` is needed in Lean: for `Λ = 0` the left side is `log 0 = 0`.) -/
theorem trivial_lower_bound (σ : K →+* ℂ) {ι : Type*} (s : Finset ι) (α : ι → K) (b : ι → ℤ) :
    -(Module.finrank ℚ K * log 2 + ∑ i ∈ s, (b i).natAbs * logHeight₁ (α i))
      ≤ log ‖σ (∏ i ∈ s, α i ^ b i) - 1‖ := by
  set P := ∏ i ∈ s, α i ^ b i
  have hL := neg_logHeight₁_le_log_norm σ (P - 1)
  rw [map_sub, map_one] at hL
  have hadd : logHeight₁ (P - 1) ≤ totalWeight K * log 2 + logHeight₁ P := by
    have := logHeight₁_add_le P (-1)
    rwa [logHeight₁_neg, logHeight₁_one, add_zero, ← sub_eq_add_neg] at this
  rw [NumberField.totalWeight_eq_finrank] at hadd
  have hP := logHeight₁_prod_zpow_le s α b
  linarith

end Matveev
