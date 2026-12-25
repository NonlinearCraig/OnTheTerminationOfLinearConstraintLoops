module

public import Matveev.MatveevConstants
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Numerics of Corollary 2.3 from Theorem 2.2 ([M], (21.7))

* `two_Cn_le_C1` (21.7): `2 C(n, χ) max{1, n/6} C₀(n, 1) ≤ C₁(n, χ)` for `n ≥ 2`, `χ ∈ {1, 2}`.
  [M] says "large `n` by the growth of `C(n)`, small `n` by direct calculation". Here one
  argument covers all `n ≥ 2`: Stirling (`n! ≥ √(2πn)(n/e)^n`), `(1 + 1/n)^n ≤ e`, and Bernoulli
  for `(30/(4e²))^n ≥ 1 + 0.015 n` (`4e² ≈ 29.56`), which leaves a polynomial inequality.
* `C0_le` (`C₀(n, D) ≤ C₀(n, 1) ln(eD)`) and `W0_le` (`W₀ ≤ 2 ln(eB)` when
  `B ≥ 1.5 D ln(eD)`).
* `C1_ge`: `C₁(n, χ) ≥ 24300 · 30^n`, for the Liouville cases.
-/

@[expose] public section

open Real

namespace Matveev

lemma log_le_half (x : ℝ) (hx : 0 < x) : log x ≤ x / 2 - 0.3 := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < x / 2)
  rw [log_div hx.ne' (by norm_num)] at h
  have := log_two_lt_d9
  linarith

/-- `(n + 1)^{n+1} ≤ e (n + 1) n^n`. -/
lemma succ_pow_le (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) ^ (n + 1) ≤ exp 1 * ((n : ℝ) + 1) * (n : ℝ) ^ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 + 1 / (n : ℝ)) ^ n ≤ exp 1 := by
    have : 1 + 1 / (n : ℝ) ≤ exp (1 / n) := by have := add_one_le_exp (1 / (n : ℝ)); linarith
    calc (1 + 1 / (n : ℝ)) ^ n ≤ (exp (1 / n)) ^ n := pow_le_pow_left₀ (by positivity) this n
      _ = exp 1 := by rw [← exp_natCast_mul]; congr 1; field_simp
  calc ((n : ℝ) + 1) ^ (n + 1) = ((n : ℝ) + 1) * ((1 + 1 / (n : ℝ)) * n) ^ n := by
        rw [pow_succ, mul_comm]; congr 2; field_simp
    _ = ((n : ℝ) + 1) * (1 + 1 / (n : ℝ)) ^ n * (n : ℝ) ^ n := by rw [mul_pow]; ring
    _ ≤ ((n : ℝ) + 1) * exp 1 * (n : ℝ) ^ n := by gcongr
    _ = _ := by ring

/-- The polynomial inequality behind (21.7). -/
lemma key_poly (x : ℝ) (hx : 2 ≤ x) :
    128 * 2.7182818286 * ((2 * x + 5) * (x + 2) * (x + 1)) * max 1 (x / 6) * (7.15 * x + 7) ≤
      27000 * 2.5 * x ^ 4 * (1 + 0.015 * x) := by
  rcases le_total x 6 with h6 | h6
  · rw [max_eq_left (by linarith)]
    nlinarith [sq_nonneg x, mul_pos (by linarith : (0 : ℝ) < x) (by linarith : (0 : ℝ) < x),
      pow_pos (by linarith : (0 : ℝ) < x) 3, pow_pos (by linarith : (0 : ℝ) < x) 4]
  · rw [max_eq_right (by linarith)]
    nlinarith [sq_nonneg x, mul_pos (by linarith : (0 : ℝ) < x) (by linarith : (0 : ℝ) < x),
      pow_pos (by linarith : (0 : ℝ) < x) 3, pow_pos (by linarith : (0 : ℝ) < x) 4,
      pow_pos (by linarith : (0 : ℝ) < x) 5]

lemma C0_one (m : ℕ) (hm : 1 ≤ m) : C0 m 1 = 4.4 * m + 7 + 5.5 * log m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [C0, mul_one, one_pow, mul_one, log_exp, mul_one,
    log_mul (exp_pos _).ne' (Real.rpow_pos_of_pos hm0 _).ne', log_exp, log_rpow hm0]

lemma C0_eq (m : ℕ) (hm : 1 ≤ m) {D : ℝ} (hD : 1 ≤ D) :
    C0 m D = 4.4 * m + 7 + 5.5 * log m + 2 * log D + log (1 + log D) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hD0 : 0 < D := by linarith
  have hL : 1 ≤ 1 + log D := by have := log_nonneg hD; linarith
  have hlD : log (exp 1 * D) = 1 + log D := by rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp]
  rw [C0, hlD, log_mul (by positivity) (by linarith), log_mul (by positivity) (by positivity),
    log_mul (exp_pos _).ne' (Real.rpow_pos_of_pos hm0 _).ne', log_exp, log_rpow hm0, log_pow]
  push_cast; ring

lemma C0_one_ge (m : ℕ) (hm : 1 ≤ m) : 3 ≤ C0 m 1 := by
  rw [C0_one m hm]
  have : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast hm)
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- `C₀(n, D) ≤ C₀(n, 1) ln(eD)`. -/
lemma C0_le (m : ℕ) (hm : 1 ≤ m) {D : ℝ} (hD : 1 ≤ D) :
    C0 m D ≤ C0 m 1 * log (exp 1 * D) := by
  have hD0 : 0 < D := by linarith
  rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp, C0_eq m hm hD]
  have h3 := C0_one_ge m hm
  rw [C0_one m hm] at h3 ⊢
  have hlD : 0 ≤ log D := log_nonneg hD
  have hll : log (1 + log D) ≤ log D := by
    have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + log D); linarith
  nlinarith

lemma C0_nonneg (m : ℕ) (hm : 1 ≤ m) {D : ℝ} (hD : 1 ≤ D) : 0 ≤ C0 m D := by
  rw [C0_eq m hm hD]
  have : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast hm)
  have : 0 ≤ log D := log_nonneg hD
  have : 0 ≤ log (1 + log D) := log_nonneg (by linarith)
  positivity

/-- `W₀ ≤ 2 ln(eB)` when `B ≥ 1.5 D ln(eD)`. -/
lemma W0_le {B D : ℝ} (hB : 1 ≤ B) (hD : 1 ≤ D) (hBD : 1.5 * D * log (exp 1 * D) ≤ B) :
    W0 B D ≤ 2 * log (exp 1 * B) := by
  have hD0 : 0 < D := by linarith
  have hB0 : 0 < B := by linarith
  have hL : 1 ≤ log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp]; have := log_nonneg hD; linarith
  rw [W0, log_mul (exp_pos 1).ne' hB0.ne']
  rw [log_exp]
  calc log (1.5 * exp 1 * B * D * log (exp 1 * D))
      = log (exp 1 * B * (1.5 * D * log (exp 1 * D))) := by ring_nf
    _ ≤ log (exp 1 * B * B) := log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left hBD (by positivity))
    _ = 1 + 2 * log B := by
        rw [log_mul (by positivity) hB0.ne', log_mul (exp_pos 1).ne' hB0.ne', log_exp]; ring
    _ ≤ 2 * (1 + log B) := by have := log_nonneg hB; linarith

lemma W0_nonneg {B D : ℝ} (hB : 1 ≤ B) (hD : 1 ≤ D) : 0 ≤ W0 B D := by
  have hD0 : 0 < D := by linarith
  have hL : 1 ≤ log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp]; have := log_nonneg hD; linarith
  have he : (2 : ℝ) ≤ exp 1 := by have := exp_one_gt_d9; linarith
  refine log_nonneg ?_
  have h1 : (1 : ℝ) ≤ 1.5 * exp 1 := by linarith
  have h2 : (1 : ℝ) ≤ 1.5 * exp 1 * B := one_le_mul_of_one_le_of_one_le h1 hB
  have h3 : (1 : ℝ) ≤ 1.5 * exp 1 * B * D := one_le_mul_of_one_le_of_one_le h2 hD
  exact one_le_mul_of_one_le_of_one_le h3 hL

/-- `C₁(n, χ) ≥ 24300 · 30^n`. -/
lemma C1_ge {m χ : ℕ} (hm : 1 ≤ m) (hχ : χ = 1 ∨ χ = 2) : 24300 * 30 ^ m ≤ C1 m χ := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have he : (2.7 : ℝ) ≤ exp 1 := by have := exp_one_gt_d9; linarith
  have hr : (1 : ℝ) ≤ (m : ℝ) ^ (3.5 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
  have hF : (0.9 : ℝ) ≤ (1 / (χ : ℝ)) * (exp 1 * m / 2) ^ χ := by
    rcases hχ with rfl | rfl
    · push_cast; nlinarith
    · push_cast
      have : (1.35 : ℝ) ≤ exp 1 * m / 2 := by nlinarith
      nlinarith
  have h30 : (30 : ℝ) ^ (m + 3) = 27000 * 30 ^ m := by rw [pow_add]; norm_num; ring
  have h0 : (0 : ℝ) ≤ 30 ^ m := by positivity
  rw [C1, h30]
  calc 24300 * (30 : ℝ) ^ m = 0.9 * (27000 * 30 ^ m) * 1 := by ring
    _ ≤ (1 / (χ : ℝ)) * (exp 1 * m / 2) ^ χ * (27000 * 30 ^ m) * (m : ℝ) ^ (3.5 : ℝ) := by
        gcongr

set_option maxHeartbeats 1000000 in
-- one chain of explicit estimates
/-- **(21.7)**: `2 C(n, χ) max{1, n/6} C₀(n, 1) ≤ C₁(n, χ)` for `n ≥ 2`. -/
theorem two_Cn_le_C1 {m χ : ℕ} (hm : 2 ≤ m) (hχ : χ = 1 ∨ χ = 2) :
    2 * Cn m χ * max 1 ((m : ℝ) / 6) * C0 m 1 ≤ C1 m χ := by
  set x : ℝ := (m : ℝ) with hxdef
  have hx2 : (2 : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast hm
  have hx0 : 0 < x := by linarith
  have he1 := exp_one_lt_d9
  have he2 := exp_one_gt_d9
  have he0 : 0 < exp 1 := exp_pos 1
  set F : ℝ := (1 / (χ : ℝ)) * (exp 1 * x / 2) ^ χ with hF
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  set M : ℝ := max 1 (x / 6) with hM
  have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  set c0 : ℝ := C0 m 1 with hc0
  have hc0' : c0 ≤ 7.15 * x + 7 := by
    rw [hc0, C0_one m (by omega)]
    have := log_le_half x hx0
    rw [← hxdef]; linarith
  have hc00 : 0 ≤ c0 := le_trans (by norm_num) (C0_one_ge m (by omega))
  -- the factor `K` of `C(n, χ) = F K`
  set K : ℝ := 16 * (1 / (m.factorial : ℝ)) * exp 1 ^ m * (2 * x + 1 + 2 * χ) * (x + 2) *
    (4 ^ (m + 1) * (x + 1) ^ (m + 1)) with hK
  have hCn : Cn m χ = F * K := by
    have hχ0 : (χ : ℝ) ≠ 0 := by rcases hχ with rfl | rfl <;> norm_num
    rw [Cn, hF, hK, mul_pow]
    field_simp
    rw [hxdef]
    ring
  have hC1 : C1 m χ = F * (27000 * 30 ^ m * x ^ (3.5 : ℝ)) := by
    rw [C1, hF, pow_add]; norm_num; ring
  -- Stirling and `(n+1)^{n+1} ≤ e (n+1) n^n`
  have hst := Stirling.le_factorial_stirling m
  rw [← hxdef] at hst
  have hsq : 0 < √(2 * π * x) := Real.sqrt_pos.mpr (by positivity)
  have hfact : 1 / (m.factorial : ℝ) ≤ exp 1 ^ m / (√(2 * π * x) * x ^ m) := by
    rw [div_pow] at hst
    have hpos : 0 < √(2 * π * x) * (x ^ m / exp 1 ^ m) := by positivity
    calc 1 / (m.factorial : ℝ) ≤ 1 / (√(2 * π * x) * (x ^ m / exp 1 ^ m)) :=
          one_div_le_one_div_of_le hpos hst
      _ = exp 1 ^ m / (√(2 * π * x) * x ^ m) := by field_simp
  have hsp := succ_pow_le m (by omega)
  rw [← hxdef] at hsp
  have hχ5 : 2 * x + 1 + 2 * (χ : ℝ) ≤ 2 * x + 5 := by
    rcases hχ with rfl | rfl <;> norm_num <;> linarith
  have hKle : K ≤ 64 * exp 1 * (4 * exp 1 ^ 2) ^ m * ((2 * x + 5) * (x + 2) * (x + 1)) /
      √(2 * π * x) := by
    calc K ≤ 16 * (exp 1 ^ m / (√(2 * π * x) * x ^ m)) * exp 1 ^ m * (2 * x + 5) * (x + 2) *
          (4 ^ (m + 1) * (exp 1 * (x + 1) * x ^ m)) := by
          rw [hK]
          gcongr
      _ = 64 * exp 1 * (4 * exp 1 ^ 2) ^ m * ((2 * x + 5) * (x + 2) * (x + 1)) /
          √(2 * π * x) := by
          rw [mul_pow, ← pow_mul, pow_succ]
          field_simp
          ring
  -- `30^n ≥ (4e²)^n (1 + 0.015 n)`
  have h4e : 4 * exp 1 ^ 2 * 1.015 ≤ 30 := by nlinarith
  have h30 : (4 * exp 1 ^ 2) ^ m * (1 + 0.015 * x) ≤ 30 ^ m := by
    have hb : 1 + (m : ℝ) * 0.015 ≤ (1 + 0.015) ^ m :=
      one_add_mul_le_pow (by norm_num) m
    calc (4 * exp 1 ^ 2) ^ m * (1 + 0.015 * x) ≤ (4 * exp 1 ^ 2) ^ m * (1 + 0.015) ^ m := by
          gcongr; rw [hxdef]; linarith
      _ = (4 * exp 1 ^ 2 * 1.015) ^ m := by
          rw [show (1 + 0.015 : ℝ) = 1.015 by norm_num, ← mul_pow]
      _ ≤ 30 ^ m := pow_le_pow_left₀ (by positivity) h4e m
  -- `x^{3.5} √(2πx) ≥ 2.5 x^4`
  have hroot : 2.5 * x ^ 4 ≤ x ^ (3.5 : ℝ) * √(2 * π * x) := by
    have h2π : (2.5 : ℝ) ≤ √(2 * π) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have := pi_gt_d2; nlinarith
    rw [Real.sqrt_mul (by positivity) x, Real.sqrt_eq_rpow x]
    have : x ^ (3.5 : ℝ) * x ^ (1 / 2 : ℝ) = x ^ 4 := by
      rw [← Real.rpow_add hx0, show (3.5 : ℝ) + 1 / 2 = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    calc 2.5 * x ^ 4 ≤ √(2 * π) * x ^ 4 := by gcongr
      _ = x ^ (3.5 : ℝ) * (√(2 * π) * x ^ (1 / 2 : ℝ)) := by rw [← this]; ring
  -- the polynomial inequality
  have hpoly := key_poly x hx2
  have hP0 : 0 ≤ (2 * x + 5) * (x + 2) * (x + 1) := by positivity
  have hpoly' : 128 * exp 1 * ((2 * x + 5) * (x + 2) * (x + 1)) * M * c0 ≤
      27000 * 2.5 * x ^ 4 * (1 + 0.015 * x) := by
    calc 128 * exp 1 * ((2 * x + 5) * (x + 2) * (x + 1)) * M * c0
        ≤ 128 * 2.7182818286 * ((2 * x + 5) * (x + 2) * (x + 1)) * M * (7.15 * x + 7) := by
          gcongr
      _ ≤ _ := hpoly
  -- assembly
  have hmain : 2 * K * M * c0 ≤ 27000 * 30 ^ m * x ^ (3.5 : ℝ) := by
    have hE : (0 : ℝ) ≤ (4 * exp 1 ^ 2) ^ m := by positivity
    have step1 : 2 * K * M * c0 ≤ 2 * (64 * exp 1 * (4 * exp 1 ^ 2) ^ m *
        ((2 * x + 5) * (x + 2) * (x + 1)) / √(2 * π * x)) * M * c0 := by gcongr
    have step2 : 2 * (64 * exp 1 * (4 * exp 1 ^ 2) ^ m * ((2 * x + 5) * (x + 2) * (x + 1)) /
        √(2 * π * x)) * M * c0 =
        (4 * exp 1 ^ 2) ^ m * (128 * exp 1 * ((2 * x + 5) * (x + 2) * (x + 1)) * M * c0) /
          √(2 * π * x) := by ring
    have step3 : (4 * exp 1 ^ 2) ^ m * (128 * exp 1 * ((2 * x + 5) * (x + 2) * (x + 1)) * M * c0)
        ≤ (4 * exp 1 ^ 2) ^ m * (27000 * 2.5 * x ^ 4 * (1 + 0.015 * x)) :=
      mul_le_mul_of_nonneg_left hpoly' hE
    have step4 : (4 * exp 1 ^ 2) ^ m * (27000 * 2.5 * x ^ 4 * (1 + 0.015 * x)) ≤
        27000 * 30 ^ m * x ^ (3.5 : ℝ) * √(2 * π * x) := by
      calc (4 * exp 1 ^ 2) ^ m * (27000 * 2.5 * x ^ 4 * (1 + 0.015 * x))
          = 27000 * ((4 * exp 1 ^ 2) ^ m * (1 + 0.015 * x)) * (2.5 * x ^ 4) := by ring
        _ ≤ 27000 * 30 ^ m * (x ^ (3.5 : ℝ) * √(2 * π * x)) := by gcongr
        _ = _ := by ring
    rw [step2] at step1
    calc 2 * K * M * c0 ≤ _ := step1
      _ ≤ 27000 * 30 ^ m * x ^ (3.5 : ℝ) := by
          rw [div_le_iff₀ hsq]; exact step3.trans step4
  rw [hCn, hC1]
  calc 2 * (F * K) * M * c0 = F * (2 * K * M * c0) := by ring
    _ ≤ F * (27000 * 30 ^ m * x ^ (3.5 : ℝ)) := mul_le_mul_of_nonneg_left hmain hF0

end Matveev
