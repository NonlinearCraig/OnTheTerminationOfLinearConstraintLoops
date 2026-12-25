module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Matveev.Liouville
import Mathlib.Algebra.FiniteSupport.Basic

/-!
# Heights of values of integer polynomials

For `P ∈ ℤ[Xᵢ : i ∈ ι]` of degree `Lᵢ` in `Xᵢ`, length `L(P) = Σ |coefficients|`, and a
point `x` in a number field `K` of degree `D`,

`D h(P(x)) ≤ D log L(P) + Σᵢ Lᵢ · D h(xᵢ)`        (`logHeight₁_aeval_le`)

and hence, by Liouville's inequality, if `P(x) ≠ 0` then for every complex embedding `σ`,

`log |σ P(x)| ≥ − D log L(P) − Σᵢ Lᵢ · D h(xᵢ)`.   (`neg_le_log_norm_aeval`)

The point is that the degree is taken *per variable*; bounding by the total degree
(as Mathlib's `Height.logHeight_eval_le` does for homogeneous polynomials) would be far too
weak for Baker's method.

The proof is place-by-place: at an archimedean place `v`,
`v(P(x)) ≤ L(P) ∏ᵢ max(v xᵢ, 1)^Lᵢ`, and at a nonarchimedean one the factor `L(P)` disappears.
-/

@[expose] public section

open Height Real MvPolynomial Finset AdmissibleAbsValues NumberField

namespace Matveev

variable {ι : Type*} [Fintype ι]

/-- The length `L(P)` of an integer polynomial: the sum of the absolute values of its
coefficients. -/
def length (P : MvPolynomial ι ℤ) : ℕ := ∑ d ∈ P.support, (P.coeff d).natAbs

section Local

variable {K : Type*} [Field K]

lemma abv_intCast_le (v : AbsoluteValue K ℝ) (c : ℤ) : v (c : K) ≤ c.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c <;> simpa using v.apply_nat_le_self n

lemma one_le_prod_max_pow (v : AbsoluteValue K ℝ) (x : ι → K) (e : ι → ℕ) :
    1 ≤ ∏ i, max (v (x i)) 1 ^ e i := by
  calc (1 : ℝ) = ∏ _i : ι, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one)
        (fun i _ ↦ one_le_pow₀ (le_max_right _ _))

/-- A monomial of `P`, evaluated at `x`, is bounded at `v` by `∏ᵢ max(v xᵢ, 1)^(deg_{Xᵢ} P)`. -/
lemma abv_monomial_le (v : AbsoluteValue K ℝ) (P : MvPolynomial ι ℤ) (x : ι → K)
    {d : ι →₀ ℕ} (hd : d ∈ P.support) :
    v (∏ i, x i ^ d i) ≤ ∏ i, max (v (x i)) 1 ^ P.degreeOf i := by
  rw [v.map_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ v.nonneg _) fun i _ ↦ ?_
  rw [v.map_pow]
  calc v (x i) ^ d i ≤ max (v (x i)) 1 ^ d i :=
        pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _
    _ ≤ max (v (x i)) 1 ^ P.degreeOf i :=
        pow_le_pow_right₀ (le_max_right _ _) (monomial_le_degreeOf i hd)

/-- Local bound at an arbitrary (in practice: archimedean) absolute value. -/
lemma abv_aeval_le (v : AbsoluteValue K ℝ) (P : MvPolynomial ι ℤ) (x : ι → K) :
    v (aeval x P) ≤ length P * ∏ i, max (v (x i)) 1 ^ P.degreeOf i := by
  rw [aeval_def, eval₂_eq', length, Nat.cast_sum, Finset.sum_mul]
  grw [AbsoluteValue.sum_le]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  rw [v.map_mul, algebraMap_int_eq, eq_intCast]
  exact mul_le_mul (abv_intCast_le v _) (abv_monomial_le v P x hd) (v.nonneg _)
    (Nat.cast_nonneg _)

/-- Local bound at a nonarchimedean absolute value. -/
lemma abv_aeval_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (P : MvPolynomial ι ℤ) (x : ι → K) :
    v (aeval x P) ≤ ∏ i, max (v (x i)) 1 ^ P.degreeOf i := by
  rcases eq_or_ne P 0 with rfl | hP
  · rw [map_zero, v.map_zero]
    exact zero_le_one.trans (one_le_prod_max_pow v x _)
  rw [aeval_def, eval₂_eq']
  obtain ⟨d, hd, hle⟩ := hv.finset_image_add_of_nonempty
    (fun d ↦ algebraMap ℤ K (P.coeff d) * ∏ i, x i ^ d i)
    (support_nonempty.mpr hP)
  refine hle.trans ?_
  rw [v.map_mul, algebraMap_int_eq, eq_intCast]
  calc _ ≤ 1 * ∏ i, max (v (x i)) 1 ^ P.degreeOf i :=
        mul_le_mul (IsNonarchimedean.apply_intCast_le_one (by simp) v.map_one v.map_neg hv)
          (abv_monomial_le v P x hd) (v.nonneg _) zero_le_one
    _ = _ := one_mul _

end Local

section NumberField

variable {K : Type*} [Field K] [NumberField K]

@[fun_prop]
lemma hasFiniteMulSupport_max_one (z : K) :
    (fun v : nonarchAbsVal (K := K) ↦ max (v.val z) 1).HasFiniteMulSupport := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Function.HasFiniteMulSupport]
  exact .max (by fun_prop (disch := assumption)) (by fun_prop)

/-- **Height of a polynomial value** (multiplicative form):
`H(P(x)) ≤ max(L(P), 1)^D · ∏ᵢ H(xᵢ)^(deg_{Xᵢ} P)`. -/
theorem mulHeight₁_aeval_le (P : MvPolynomial ι ℤ) (x : ι → K) :
    mulHeight₁ (aeval x P) ≤
      max (length P : ℝ) 1 ^ Module.finrank ℚ K * ∏ i, mulHeight₁ (x i) ^ P.degreeOf i := by
  set L : ℝ := max (length P : ℝ) 1 with hL_def
  have hL : 1 ≤ L := le_max_right _ _
  set y := aeval x P
  set M : AbsoluteValue K ℝ → ℝ := fun v ↦ ∏ i, max (v (x i)) 1 ^ P.degreeOf i with hM_def
  have hM : ∀ v, 1 ≤ M v := fun v ↦ one_le_prod_max_pow v x _
  -- Unfold all heights into archimedean and nonarchimedean parts.
  simp only [Height.mulHeight₁_eq, NumberField.prod_archAbsVal_eq, mul_pow,
    Finset.prod_mul_distrib]
  rw [← mul_assoc]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ ↦ by positivity)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hL) _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
  · -- archimedean part
    have hloc : ∀ w : InfinitePlace K, max (w.val y) 1 ≤ L * M w.val := fun w ↦
      max_le ((abv_aeval_le w.val P x).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (hM _))))
        (one_le_mul_of_one_le_of_one_le hL (hM _))
    calc ∏ w : InfinitePlace K, max (w.val y) 1 ^ w.mult
        ≤ ∏ w : InfinitePlace K, (L * M w.val) ^ w.mult :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
            fun w _ ↦ pow_le_pow_left₀ (by positivity) (hloc w) _
      _ = L ^ Module.finrank ℚ K *
            ∏ i, (∏ w : InfinitePlace K, max (w.val (x i)) 1 ^ w.mult) ^ P.degreeOf i := by
          simp only [mul_pow, Finset.prod_mul_distrib]
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
          congr 1
          simp only [hM_def, ← Finset.prod_pow]
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun w _ ↦ ?_
          rw [← pow_mul, ← pow_mul, mul_comm]
  · -- nonarchimedean part
    have hfin : ∀ i, (fun v : nonarchAbsVal (K := K) ↦
        max (v.val (x i)) 1 ^ P.degreeOf i).HasFiniteMulSupport := fun i ↦
      (hasFiniteMulSupport_max_one (x i)).fun_pow _
    calc ∏ᶠ v : nonarchAbsVal (K := K), max (v.val y) 1
        ≤ ∏ᶠ v : nonarchAbsVal (K := K), M v.val := by
          refine finprod_le_finprod₀ (hasFiniteMulSupport_max_one y) (fun _ ↦ by positivity) ?_
            fun v ↦ ?_
          · simp only [hM_def]
            exact .prod hfin _
          · exact max_le (abv_aeval_le_of_isNonarchimedean (isNonarchimedean _ v.prop) P x)
              (hM _)
      _ = ∏ i, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (x i)) 1) ^ P.degreeOf i := by
          simp only [hM_def]
          rw [finprod_prod_comm _ _ fun i _ ↦ hfin i]
          exact Finset.prod_congr rfl fun i _ ↦
            (finprod_pow (hasFiniteMulSupport_max_one (x i)) _).symm

/-- **Height of a polynomial value**: `D h(P(x)) ≤ D log L(P) + Σᵢ deg_{Xᵢ}(P) · D h(xᵢ)`. -/
theorem logHeight₁_aeval_le (P : MvPolynomial ι ℤ) (x : ι → K) :
    logHeight₁ (aeval x P) ≤
      Module.finrank ℚ K * log (length P) + ∑ i, P.degreeOf i * logHeight₁ (x i) := by
  have hlog : log (max (length P : ℝ) 1) = log (length P) := by
    rcases Nat.eq_zero_or_pos (length P) with h | h
    · simp [h]
    · rw [max_eq_left (by exact_mod_cast Nat.succ_le_of_lt h)]
  have h := log_le_log (by positivity) (mulHeight₁_aeval_le P x)
  rw [log_mul (by positivity) (by positivity), log_pow, hlog, log_prod (fun i _ ↦ by positivity)]
    at h
  simpa only [logHeight₁_eq_log_mulHeight₁, log_pow] using h

/-- **Liouville's inequality for polynomial values.** If `P(x) ≠ 0` then for every complex
embedding `σ`, `log |σ P(x)| ≥ − D log L(P) − Σᵢ deg_{Xᵢ}(P) · D h(xᵢ)`.
(As with `neg_logHeight₁_le_log_norm`, `P(x) ≠ 0` is not needed in Lean: `log 0 = 0`.) -/
theorem neg_le_log_norm_aeval (σ : K →+* ℂ) (P : MvPolynomial ι ℤ) (x : ι → K) :
    -(Module.finrank ℚ K * log (length P) + ∑ i, P.degreeOf i * logHeight₁ (x i))
      ≤ log ‖σ (aeval x P)‖ := by
  have h₁ := logHeight₁_aeval_le P x
  have h₂ := neg_logHeight₁_le_log_norm σ (aeval x P)
  linarith

end NumberField

end Matveev
