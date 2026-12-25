module

public import Matveev.GenBinom
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.Order.Antidiag.Pi

/-!
# [M] Lemma 8.3

Blueprint M6c2a. Let `x, y ∈ ℂ^J`, `m ∈ ℕ₀^J` with `‖m‖ ≤ M` (sum-norms), and
`γ₀ ≥ ‖m‖ + ‖x‖ + ‖y‖`. Put
`𝒟 = Σ_{‖t‖ = M − ‖m‖} (|x^t|/t!) · |Δ(y, m)|`, with `Δ(y, m) = ∏_j Δ(y_j, m_j)`.
Then
* `𝒟 ≤ γ₀^M/M!` (`lemma83_D_le`), and
* `(γ₀/μ)^{μ−M} 𝒟 ≤ (1.1/√(2πμ)) (eγ₀/μ)^μ` for every real `μ > 0` (`lemma83`).

[M] assumes `M ≤ μ` and `μ ≥ 1`; neither is needed here.

The first part is the multinomial theorem: `|Δ(y, k)| ≤ (|y| + k)^k/k!`, and products of
`a^k/k!` are terms of `(Σ a)^n/n!`. The second part reduces to `μ^M/M! ≤ 1.1 e^μ/√(2πμ)`
(`pow_div_factorial_le`, [M] (8.5)). It uses the tangent bound
`μ^{2M+1} e^{−2μ} ≤ (M + ½)^{2M+1} e^{−(2M+1)}`, Stirling for `M ≥ 3`, and direct numerics for
`M = 0, 1, 2`.
-/

@[expose] public section

open Polynomial Finset Real

namespace Matveev

/-- `|Δ(y, k)| ≤ (|y| + k)^k/k!`. -/
lemma norm_mBinom_le (k : ℕ) (y : ℂ) :
    ‖(mBinom ℂ k).eval y‖ ≤ (‖y‖ + k) ^ k / k.factorial := by
  rw [mBinom, eval_mul, eval_C, eval_prod, norm_mul, norm_inv, Complex.norm_natCast, norm_prod,
    inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ∏ i ∈ range k, ‖(X + C (i : ℂ)).eval y‖ ≤ ∏ _i ∈ range k, (‖y‖ + k) := by
        refine prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i hi ↦ ?_
        rw [eval_add, eval_X, eval_C]
        have hik : (i : ℝ) ≤ k := by exact_mod_cast (mem_range.mp hi).le
        calc ‖y + (i : ℂ)‖ ≤ ‖y‖ + ‖(i : ℂ)‖ := norm_add_le _ _
          _ = ‖y‖ + i := by rw [Complex.norm_natCast]
          _ ≤ ‖y‖ + k := by linarith
    _ = (‖y‖ + k) ^ k := by rw [prod_const, card_range]

/-- The multinomial theorem divided by `n!`:
`Σ_{‖t‖ = n} ∏_j a_j^{t_j}/t_j! = (Σ_j a_j)^n/n!`. -/
lemma sum_piAntidiag_prod_div {J : Type*} [Fintype J] [DecidableEq J] (a : J → ℝ) (n : ℕ) :
    ∑ t ∈ piAntidiag univ n, ∏ j, a j ^ t j / (t j).factorial =
      (∑ j, a j) ^ n / n.factorial := by
  rw [sum_pow_eq_sum_piAntidiag, sum_div]
  refine sum_congr rfl fun t ht ↦ ?_
  have hsum : ∑ j, t j = n := (mem_piAntidiag.mp ht).1
  have hspec := Nat.multinomial_spec univ t
  rw [hsum] at hspec
  have hf : (0 : ℝ) < ∏ j, ((t j).factorial : ℝ) := by positivity
  have hn : (n.factorial : ℝ) = (∏ j, ((t j).factorial : ℝ)) * Nat.multinomial univ t := by
    exact_mod_cast hspec.symm
  have hmu : (0 : ℝ) < Nat.multinomial univ t := by exact_mod_cast Nat.multinomial_pos _ _
  rw [hn, prod_div_distrib]
  field_simp

/-- `∏_j a_j^{m_j}/m_j! ≤ (Σ_j a_j)^{‖m‖}/‖m‖!` for `a ≥ 0`. -/
lemma prod_pow_div_le {J : Type*} [Fintype J] [DecidableEq J] (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (m : J → ℕ) :
    ∏ j, a j ^ m j / (m j).factorial ≤ (∑ j, a j) ^ (∑ j, m j) / (∑ j, m j).factorial := by
  rw [← sum_piAntidiag_prod_div]
  refine single_le_sum (f := fun t : J → ℕ ↦ ∏ j, a j ^ t j / ((t j).factorial : ℝ))
    (fun t _ ↦ prod_nonneg fun j _ ↦ by have := ha j; positivity) ?_
  rw [mem_piAntidiag]; exact ⟨rfl, fun j _ ↦ mem_univ j⟩

/-- `A^p/p! · B^q/q! ≤ (A + B)^{p+q}/(p + q)!` for `A, B ≥ 0`. -/
lemma pow_div_mul_pow_div_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (p q : ℕ) :
    A ^ p / p.factorial * (B ^ q / q.factorial) ≤ (A + B) ^ (p + q) / (p + q).factorial := by
  have h := prod_pow_div_le (J := Fin 2) ![A, B] (fun j ↦ by fin_cases j <;> simpa) ![p, q]
  rw [div_mul_div_comm]
  simpa [Fin.sum_univ_two, Fin.prod_univ_two] using h

/-- **[M] Lemma 8.3, first inequality** (8.4): `𝒟 ≤ γ₀^M/M!`. -/
theorem lemma83_D_le {J : Type*} [Fintype J] [DecidableEq J] (x y : J → ℂ) (m : J → ℕ)
    (M : ℕ) (hm : ∑ j, m j ≤ M) {γ₀ : ℝ}
    (hγ : (∑ j, (m j : ℝ)) + ∑ j, ‖x j‖ + ∑ j, ‖y j‖ ≤ γ₀) :
    ∑ t ∈ piAntidiag univ (M - ∑ j, m j),
        (∏ j, ‖x j‖ ^ t j / (t j).factorial) * ∏ j, ‖(mBinom ℂ (m j)).eval (y j)‖ ≤
      γ₀ ^ M / M.factorial := by
  set q := M - ∑ j, m j with hq
  have hΔ : ∏ j, ‖(mBinom ℂ (m j)).eval (y j)‖ ≤
      (∑ j, (‖y j‖ + m j)) ^ (∑ j, m j) / (∑ j, m j).factorial := by
    calc ∏ j, ‖(mBinom ℂ (m j)).eval (y j)‖ ≤ ∏ j, (‖y j‖ + m j) ^ m j / (m j).factorial :=
          prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ norm_mBinom_le (m j) (y j)
      _ ≤ _ := prod_pow_div_le _ (fun j ↦ by positivity) m
  have hΔ0 : 0 ≤ ∏ j, ‖(mBinom ℂ (m j)).eval (y j)‖ := prod_nonneg fun j _ ↦ norm_nonneg _
  rw [← sum_mul, sum_piAntidiag_prod_div]
  have hA : 0 ≤ ∑ j, ‖x j‖ := sum_nonneg fun j _ ↦ norm_nonneg _
  have hB : 0 ≤ ∑ j, (‖y j‖ + (m j : ℝ)) := sum_nonneg fun j _ ↦ by positivity
  have hqm : q + ∑ j, m j = M := by omega
  calc (∑ j, ‖x j‖) ^ q / q.factorial * ∏ j, ‖(mBinom ℂ (m j)).eval (y j)‖
      ≤ (∑ j, ‖x j‖) ^ q / q.factorial *
          ((∑ j, (‖y j‖ + m j)) ^ (∑ j, m j) / (∑ j, m j).factorial) :=
        mul_le_mul_of_nonneg_left hΔ (by positivity)
    _ ≤ (∑ j, ‖x j‖ + ∑ j, (‖y j‖ + m j)) ^ (q + ∑ j, m j) / (q + ∑ j, m j).factorial :=
        pow_div_mul_pow_div_le hA hB _ _
    _ = (∑ j, ‖x j‖ + ∑ j, (‖y j‖ + m j)) ^ M / M.factorial := by rw [hqm]
    _ ≤ γ₀ ^ M / M.factorial := by
        refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (add_nonneg hA hB) ?_ M)
          (by positivity)
        rw [sum_add_distrib]; linarith

/-- The tangent bound: `μ^{2M+1} e^{−2μ} ≤ (M + ½)^{2M+1} e^{−(2M+1)}` for `μ > 0`. -/
lemma pow_mul_exp_le (M : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    μ ^ (2 * M + 1) * exp (-(2 * μ)) ≤
      ((M : ℝ) + 1 / 2) ^ (2 * M + 1) * exp (-(2 * (M : ℝ) + 1)) := by
  have ha : (0 : ℝ) < (M : ℝ) + 1 / 2 := by positivity
  have hl := log_le_sub_one_of_pos (div_pos hμ ha)
  rw [log_div hμ.ne' ha.ne'] at hl
  have hk : (2 * (M : ℝ) + 1) * (log μ - log ((M : ℝ) + 1 / 2)) ≤ 2 * μ - (2 * M + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * M + 1)
    have h2 : (2 * (M : ℝ) + 1) * (μ / ((M : ℝ) + 1 / 2) - 1) = 2 * μ - (2 * M + 1) := by
      field_simp
    linarith
  rw [← exp_log (pow_pos hμ _), ← exp_log (pow_pos ha _), ← exp_add, ← exp_add, exp_le_exp,
    log_pow, log_pow]
  push_cast
  linarith

/-- `2πμ (μ^M)² ≤ 1.21 e^{2μ} (M!)²` for `μ > 0`, the squared form of [M] (8.5). -/
lemma two_pi_mul_sq_le (M : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    2 * π * μ * (μ ^ M) ^ 2 ≤ 1.21 * exp (2 * μ) * (M.factorial : ℝ) ^ 2 := by
  have ht := pow_mul_exp_le M hμ
  have hpi := pi_lt_d4
  have hpi0 := pi_pos
  have he := exp_one_gt_d9
  have hLHS : 2 * π * μ * (μ ^ M) ^ 2 =
      2 * π * (μ ^ (2 * M + 1) * exp (-(2 * μ))) * exp (2 * μ) := by
    have hx : exp (-(2 * μ)) * exp (2 * μ) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    calc 2 * π * μ * (μ ^ M) ^ 2 = 2 * π * μ * (μ ^ M) ^ 2 * (exp (-(2 * μ)) * exp (2 * μ)) := by
          rw [hx, mul_one]
      _ = _ := by ring
  have key : 2 * π * (((M : ℝ) + 1 / 2) ^ (2 * M + 1) * exp (-(2 * (M : ℝ) + 1))) ≤
      1.21 * (M.factorial : ℝ) ^ 2 := by
    rw [exp_neg, ← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ (exp_pos _)]
    rcases Nat.lt_or_ge M 3 with hM | hM
    · interval_cases M
      · norm_num
        nlinarith
      · norm_num
        have h3 : (2.7182818283 : ℝ) ^ 3 ≤ exp 3 := by
          rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← exp_one_pow]
          exact pow_le_pow_left₀ (by norm_num) he.le 3
        nlinarith
      · norm_num
        have h5 : (2.7182818283 : ℝ) ^ 5 ≤ exp 5 := by
          rw [show (5 : ℝ) = (5 : ℕ) by norm_num, ← exp_one_pow]
          exact pow_le_pow_left₀ (by norm_num) he.le 5
        nlinarith
    · -- Stirling: `(M!)² ≥ 2πM (M/e)^{2M}`
      have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      have hst := Stirling.le_factorial_stirling M
      have hst2 : 2 * π * M * ((M : ℝ) / exp 1) ^ (2 * M) ≤ (M.factorial : ℝ) ^ 2 := by
        have h0 : 0 ≤ √(2 * π * M) * ((M : ℝ) / exp 1) ^ M := by positivity
        have := pow_le_pow_left₀ h0 hst 2
        rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm M 2] at this
        exact this
      -- `(1 + 1/(2M))^{2M+1} ≤ e · e^{1/(2M)} ≤ 1.2 e`
      have hratio : ((M : ℝ) + 1 / 2) ^ (2 * M + 1) ≤ 1.2 * exp 1 * (M : ℝ) ^ (2 * M + 1) := by
        have h1 : ((M : ℝ) + 1 / 2) = M * (1 + 1 / (2 * M)) := by field_simp
        have h2 : (1 + 1 / (2 * (M : ℝ))) ^ (2 * M + 1) ≤ exp ((2 * M + 1) / (2 * M)) := by
          calc (1 + 1 / (2 * (M : ℝ))) ^ (2 * M + 1) ≤ exp (1 / (2 * M)) ^ (2 * M + 1) := by
                refine pow_le_pow_left₀ (by positivity) ?_ _
                have := add_one_le_exp (1 / (2 * (M : ℝ))); linarith
            _ = exp ((2 * M + 1) / (2 * M)) := by
                rw [← exp_natCast_mul]; congr 1; push_cast; field_simp
        have h3 : exp ((2 * (M : ℝ) + 1) / (2 * M)) ≤ 1.2 * exp 1 := by
          have h4 : (2 * (M : ℝ) + 1) / (2 * M) = 1 + 1 / (2 * M) := by field_simp
          rw [h4, exp_add, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (exp_pos 1).le
          have h5 : 1 / (2 * (M : ℝ)) ≤ 1 / 6 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (3 : ℝ) ≤ M := by exact_mod_cast hM
            linarith
          have h6 := add_one_le_exp (-(1 / 6 : ℝ))
          have h7 : exp (1 / 6 : ℝ) * exp (-(1 / 6 : ℝ)) = 1 := by rw [← exp_add]; norm_num
          have h8 : exp (1 / 6 : ℝ) ≤ 1.2 := by nlinarith [exp_pos (1 / 6 : ℝ)]
          exact (exp_le_exp.mpr h5).trans h8
        rw [h1, mul_pow, mul_comm ((M : ℝ) ^ (2 * M + 1))]
        exact mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity)
      have hexp : exp (2 * (M : ℝ) + 1) = exp 1 * exp 1 ^ (2 * M) := by
        rw [← exp_natCast_mul, ← exp_add]; push_cast; ring_nf
      have hMe : ((M : ℝ) / exp 1) ^ (2 * M) = (M : ℝ) ^ (2 * M) / exp 1 ^ (2 * M) := div_pow _ _ _
      rw [hMe] at hst2
      have hE0 : 0 < exp 1 ^ (2 * M) := by positivity
      rw [hexp]
      calc 2 * π * ((M : ℝ) + 1 / 2) ^ (2 * M + 1)
          ≤ 2 * π * (1.2 * exp 1 * (M : ℝ) ^ (2 * M + 1)) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = 1.2 * (exp 1 * exp 1 ^ (2 * M)) *
              (2 * π * M * ((M : ℝ) ^ (2 * M) / exp 1 ^ (2 * M))) := by
            field_simp; ring
        _ ≤ 1.2 * (exp 1 * exp 1 ^ (2 * M)) * (M.factorial : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hst2 (by positivity)
        _ ≤ 1.21 * (M.factorial : ℝ) ^ 2 * (exp 1 * exp 1 ^ (2 * M)) := by
            have : 0 ≤ (exp 1 * exp 1 ^ (2 * M)) * (M.factorial : ℝ) ^ 2 := by positivity
            nlinarith
  rw [hLHS]
  calc 2 * π * (μ ^ (2 * M + 1) * exp (-(2 * μ))) * exp (2 * μ)
      ≤ 2 * π * (((M : ℝ) + 1 / 2) ^ (2 * M + 1) * exp (-(2 * (M : ℝ) + 1))) * exp (2 * μ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (exp_pos _).le
    _ ≤ 1.21 * (M.factorial : ℝ) ^ 2 * exp (2 * μ) :=
        mul_le_mul_of_nonneg_right key (exp_pos _).le
    _ = _ := by ring

/-- [M] (8.5): `μ^M/M! ≤ (1.1/√(2πμ)) e^μ` for `μ > 0`. -/
theorem pow_div_factorial_le (M : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    μ ^ M / M.factorial ≤ 1.1 / √(2 * π * μ) * exp μ := by
  have hs : 0 < √(2 * π * μ) := Real.sqrt_pos.mpr (by positivity)
  have hf : (0 : ℝ) < M.factorial := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  have h0 : 0 ≤ μ ^ M / M.factorial * √(2 * π * μ) := by positivity
  have h1 : 0 ≤ 1.1 * exp μ := by positivity
  rw [← pow_le_pow_iff_left₀ h0 h1 (two_ne_zero)]
  rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, mul_pow, ← exp_natCast_mul]
  have hcore := two_pi_mul_sq_le M hμ
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  push_cast
  calc (μ ^ M) ^ 2 * (2 * π * μ) = 2 * π * μ * (μ ^ M) ^ 2 := by ring
    _ ≤ 1.21 * exp (2 * μ) * (M.factorial : ℝ) ^ 2 := hcore
    _ = 1.1 ^ 2 * exp (2 * μ) * (M.factorial : ℝ) ^ 2 := by norm_num

/-- **[M] Lemma 8.3** (8.4), second inequality:
`(γ₀/μ)^{μ−M} 𝒟 ≤ (1.1/√(2πμ)) (eγ₀/μ)^μ` for `μ, γ₀ > 0`. -/
theorem lemma83 {J : Type*} [Fintype J] [DecidableEq J] (x y : J → ℂ) (m : J → ℕ)
    (M : ℕ) (hm : ∑ j, m j ≤ M) {γ₀ μ : ℝ} (hμ : 0 < μ) (hγ0 : 0 < γ₀)
    (hγ : (∑ j, (m j : ℝ)) + ∑ j, ‖x j‖ + ∑ j, ‖y j‖ ≤ γ₀) :
    (γ₀ / μ) ^ (μ - M) * ∑ t ∈ piAntidiag univ (M - ∑ j, m j),
        (∏ j, ‖x j‖ ^ t j / (t j).factorial) * ∏ j, ‖(mBinom ℂ (m j)).eval (y j)‖ ≤
      1.1 / √(2 * π * μ) * (exp 1 * γ₀ / μ) ^ μ := by
  have hD := lemma83_D_le x y m M hm hγ
  have hq : 0 < γ₀ / μ := div_pos hγ0 hμ
  have hpos : 0 < (γ₀ / μ) ^ (μ - M) := rpow_pos_of_pos hq _
  have hcore := pow_div_factorial_le M hμ
  have hsplit : (γ₀ / μ) ^ (μ - M) * (γ₀ ^ M / M.factorial) =
      (γ₀ / μ) ^ μ * (μ ^ M / M.factorial) := by
    rw [rpow_sub hq, rpow_natCast, div_pow]
    field_simp
  have hrhs : (exp 1 * γ₀ / μ) ^ μ = exp μ * (γ₀ / μ) ^ μ := by
    rw [mul_div_assoc, mul_rpow (exp_pos 1).le hq.le, exp_one_rpow]
  calc (γ₀ / μ) ^ (μ - M) * ∑ t ∈ piAntidiag univ (M - ∑ j, m j),
        (∏ j, ‖x j‖ ^ t j / (t j).factorial) * ∏ j, ‖(mBinom ℂ (m j)).eval (y j)‖
      ≤ (γ₀ / μ) ^ (μ - M) * (γ₀ ^ M / M.factorial) := mul_le_mul_of_nonneg_left hD hpos.le
    _ = (γ₀ / μ) ^ μ * (μ ^ M / M.factorial) := hsplit
    _ ≤ (γ₀ / μ) ^ μ * (1.1 / √(2 * π * μ) * exp μ) :=
        mul_le_mul_of_nonneg_left hcore (rpow_pos_of_pos hq _).le
    _ = _ := by rw [hrhs]; ring

end Matveev
