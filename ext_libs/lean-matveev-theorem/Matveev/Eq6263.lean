module

public import Matveev.W0Numerics

/-!
# (6.2) and (6.3) from (6.1) and (5.2) ([M] §6)

Blueprint M6c7b2. Let `0.99·C(n)C₀W₀D²Ω ≤ nBA₀` ((6.1), `A₀ = A_{j₀}`) and
`(Ω/A₀)ξ₀(n − 1)D ln(e^{n+3}D) > 1` ((5.2) for the other `n − 1` logarithms). With `x = ln D`,
`ℓ = n + 3 + x`:
* `0.99·C(n)C₀W₀D ≤ nBξ₀(n − 1)ℓ`;
* `e^{W₀} = 1.5eBD(1 + x) ≥ K W₀ D²`, `K = 1.5e·0.99·C(n)(4.4n + 7)/((n + 3)nξ₀(n − 1))`, since
  `C₀(1 + x)(n + 3) ≥ (4.4n + 7)ℓ`;
* so `w = W₀ − 2x` has `w − ln w ≥ ln K ≥ T − ln T`, `T = 2.25n + 1.5 ln n + 13` (`w0_core`), and
  `w ≥ T` because `t − ln t` is increasing on `[1, ∞)`. This is (6.3); (6.2) follows since
  `W₀ ≥ 2ℓ`.
-/

@[expose] public section

open Real

namespace Matveev

/-- `a − ln a < b − ln b` for `1 ≤ a < b`. -/
lemma sub_log_lt {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) : a - log a < b - log b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h1 : log (b / a) < b / a - 1 :=
    log_lt_sub_one_of_pos (by positivity) (by
      intro h; rw [div_eq_one_iff_eq ha0.ne'] at h; linarith)
  have h2 : b / a - 1 ≤ b - a := by
    rw [div_sub_one ha0.ne', div_le_iff₀ ha0]; nlinarith
  rw [log_div hb0.ne' ha0.ne'] at h1
  linarith

set_option maxHeartbeats 400000 in
/-- **(6.2) and (6.3)** (see the module docstring). -/
theorem eq62_63 {n κ : ℕ} (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) {D B Ω A₀ : ℝ} (hD : 1 ≤ D)
    (hB : 1 ≤ B) (hA₀ : 0 < A₀)
    (hL : 0.99 * (Cn n κ * C0 n D * W0 B D * D ^ 2 * Ω) ≤ n * (B * A₀))
    (h52 : 1 < Ω / A₀ * xi0 (n - 1) κ * D * log (exp ((n : ℝ) + 3) * D)) :
    1.98 * Cn n κ * C0 n D * D / (n * xi0 (n - 1) κ) ≤ B ∧
      2.25 * (n : ℝ) + 1.5 * log n + 13 + 2 * log D ≤ W0 B D := by
  have hD0 : 0 < D := by linarith
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set x := log D with hx
  have hx0 : 0 ≤ x := log_nonneg hD
  have hlogn : 0 ≤ log (n : ℝ) := log_nonneg (by linarith)
  have hξ := xi0_pos (n - 1) κ hκ
  have hC := Cn_nonneg n κ
  have hCpos : 0 < Cn n κ := by
    have := Cn_ge_pow n κ (by omega) hκ; have : (0 : ℝ) < 29.55 ^ (n - 1) := by positivity
    linarith
  set ℓ := (n : ℝ) + 3 + x with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hlogE : log (exp ((n : ℝ) + 3) * D) = ℓ := by
    rw [log_mul (exp_pos _).ne' hD0.ne', log_exp]
  rw [hlogE] at h52
  -- `C₀ ≥ 4.4n + 7 + 2x`, `W₀ = ln(1.5eB) + x + ln(1 + x)`
  have hlog1 : log (exp 1 * D) = 1 + x := by rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp]
  have hC0 : 4.4 * (n : ℝ) + 7 + 2 * x ≤ C0 n D := by
    unfold C0
    rw [hlog1]
    have h1x : (0 : ℝ) < 1 + x := by linarith
    rw [log_mul (by positivity) h1x.ne', log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_exp, log_pow,
      log_rpow (by linarith : (0 : ℝ) < n)]
    have := log_nonneg (show (1 : ℝ) ≤ 1 + x by linarith)
    push_cast
    nlinarith
  have hW1 := W0_ge_one hB hD
  have hW0e : exp (W0 B D) = 1.5 * exp 1 * B * D * (1 + x) := by
    unfold W0
    rw [hlog1, exp_log (by positivity)]
  -- step 1: `0.99·C·C₀·W₀·D ≤ nBξ₀ℓ`
  have hstep1 : 0.99 * Cn n κ * C0 n D * W0 B D * D ≤ n * B * xi0 (n - 1) κ * ℓ := by
    have hΩ : A₀ < Ω * xi0 (n - 1) κ * D * ℓ := by
      have := (lt_div_iff₀ hA₀).mp (by
        have e : Ω / A₀ * xi0 (n - 1) κ * D * ℓ = (Ω * xi0 (n - 1) κ * D * ℓ) / A₀ := by ring
        rw [← e]; exact h52)
      linarith
    have hC0pos : 0 < C0 n D := by linarith
    have hP : 0 ≤ 0.99 * Cn n κ * C0 n D * W0 B D * D := by positivity
    have := mul_le_mul_of_nonneg_left hΩ.le hP
    have h2 := mul_le_mul_of_nonneg_right hL (show 0 ≤ xi0 (n - 1) κ * ℓ by positivity)
    have e1 : 0.99 * Cn n κ * C0 n D * W0 B D * D * (Ω * xi0 (n - 1) κ * D * ℓ) =
        0.99 * (Cn n κ * C0 n D * W0 B D * D ^ 2 * Ω) * (xi0 (n - 1) κ * ℓ) := by ring
    have e2 : (n : ℝ) * (B * A₀) * (xi0 (n - 1) κ * ℓ) = A₀ * (n * B * xi0 (n - 1) κ * ℓ) := by ring
    rw [e1] at this
    rw [e2] at h2
    have h3 : 0.99 * Cn n κ * C0 n D * W0 B D * D * A₀ ≤ A₀ * (n * B * xi0 (n - 1) κ * ℓ) := by
      linarith
    rw [mul_comm _ A₀] at h3
    exact le_of_mul_le_mul_left h3 hA₀
  -- step 2: `e^{W₀} ≥ K W₀ D²`
  set K := 1.5 * exp 1 * 0.99 * Cn n κ * (4.4 * n + 7) / (((n : ℝ) + 3) * n * xi0 (n - 1) κ)
    with hK
  have hK0 : 0 < K := by positivity
  have hstep2 : K * W0 B D * D ^ 2 ≤ exp (W0 B D) := by
    rw [hW0e]
    have hpoly : (4.4 * (n : ℝ) + 7) * ℓ ≤ C0 n D * (1 + x) * ((n : ℝ) + 3) := by
      have : (4.4 * (n : ℝ) + 7) * ℓ ≤ (4.4 * n + 7 + 2 * x) * (1 + x) * ((n : ℝ) + 3) := by
        rw [hℓ]
        nlinarith [mul_nonneg hx0 (show (0 : ℝ) ≤ (4.4 * n + 7) * (n + 2) by positivity),
          mul_nonneg (mul_nonneg hx0 (show (0 : ℝ) ≤ 1 + x by linarith))
            (show (0 : ℝ) ≤ (n : ℝ) + 3 by positivity)]
      refine this.trans ?_
      gcongr
    have hden : 0 < ((n : ℝ) + 3) * n * xi0 (n - 1) κ := by positivity
    rw [hK, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hden]
    -- `1.5e·0.99·C(4.4n+7)W₀D² ≤ 1.5eBD(1+x)(n+3)nξ₀`
    have h1 : 0.99 * Cn n κ * W0 B D * D * ((4.4 * n + 7) * ℓ) ≤
        0.99 * Cn n κ * W0 B D * D * (C0 n D * (1 + x) * ((n : ℝ) + 3)) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    have h2 : 0.99 * Cn n κ * C0 n D * W0 B D * D * ((1 + x) * ((n : ℝ) + 3)) ≤
        n * B * xi0 (n - 1) κ * ℓ * ((1 + x) * ((n : ℝ) + 3)) :=
      mul_le_mul_of_nonneg_right hstep1 (by positivity)
    have key : 0.99 * Cn n κ * W0 B D * D * (4.4 * n + 7) ≤
        B * (1 + x) * ((n : ℝ) + 3) * n * xi0 (n - 1) κ := by
      have h4 : 0.99 * Cn n κ * W0 B D * D * (4.4 * n + 7) * ℓ ≤
          B * (1 + x) * ((n : ℝ) + 3) * n * xi0 (n - 1) κ * ℓ := by
        calc 0.99 * Cn n κ * W0 B D * D * (4.4 * n + 7) * ℓ
            = 0.99 * Cn n κ * W0 B D * D * ((4.4 * n + 7) * ℓ) := by ring
          _ ≤ 0.99 * Cn n κ * W0 B D * D * (C0 n D * (1 + x) * ((n : ℝ) + 3)) := h1
          _ = 0.99 * Cn n κ * C0 n D * W0 B D * D * ((1 + x) * ((n : ℝ) + 3)) := by ring
          _ ≤ n * B * xi0 (n - 1) κ * ℓ * ((1 + x) * ((n : ℝ) + 3)) := h2
          _ = B * (1 + x) * ((n : ℝ) + 3) * n * xi0 (n - 1) κ * ℓ := by ring
      exact le_of_mul_le_mul_right h4 hℓ0
    calc 1.5 * exp 1 * 0.99 * Cn n κ * (4.4 * n + 7) * W0 B D * D ^ 2
        = (1.5 * exp 1 * D) * (0.99 * Cn n κ * W0 B D * D * (4.4 * n + 7)) := by ring
      _ ≤ (1.5 * exp 1 * D) * (B * (1 + x) * ((n : ℝ) + 3) * n * xi0 (n - 1) κ) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 1.5 * exp 1 * B * D * (1 + x) * (((n : ℝ) + 3) * n * xi0 (n - 1) κ) := by ring
  -- step 3: `w = W₀ − 2x ≥ T`
  set w := W0 B D - 2 * x with hw
  have hew : K * W0 B D ≤ exp w := by
    rw [hw, exp_sub, le_div_iff₀ (exp_pos _)]
    have : exp (2 * x) = D ^ 2 := by rw [hx, ← log_rpow hD0, exp_log (by positivity)]; norm_num
    rw [this]; exact hstep2
  have hww : w ≤ W0 B D := by rw [hw]; linarith
  -- `ln K ≥ T − ln(2.25n + 13)` from `w0_core`
  set T := 2.25 * (n : ℝ) + 1.5 * log n + 13 with hT
  have hcore := w0_core n κ hκ hn
  unfold w0L w0R at hcore
  have hT13 : 0 < 2.25 * (n : ℝ) + 13 := by positivity
  have hlogK : T - log (2.25 * (n : ℝ) + 13) ≤ log K := by
    have hK' : exp (2.25 * n + 13) * (n * √(n : ℝ)) ≤ K * (2.25 * n + 13) := by
      rw [hK, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc exp (2.25 * n + 13) * (n * √(n : ℝ)) * (((n : ℝ) + 3) * n * xi0 (n - 1) κ)
          = exp (2.25 * n + 13) * n * √(n : ℝ) * ((n : ℝ) + 3) * n * xi0 (n - 1) κ := by ring
        _ ≤ _ := hcore
        _ = _ := by ring
    have hsq : n * √(n : ℝ) = exp (1.5 * log n) := by
      rw [show (1.5 : ℝ) * log n = log n + (1 / 2) * log n by ring, exp_add, exp_log (by linarith),
        ← log_rpow (by linarith), exp_log (by positivity), Real.sqrt_eq_rpow]
    rw [hsq, ← exp_add] at hK'
    have := log_le_log (exp_pos _) hK'
    rw [log_exp, log_mul hK0.ne' hT13.ne'] at this
    rw [hT]; linarith
  have hTge : 2.25 * (n : ℝ) + 13 ≤ T := by rw [hT]; linarith
  have hT1 : 1 ≤ 2.25 * (n : ℝ) + 13 := by linarith
  have hlogT : log (2.25 * (n : ℝ) + 13) ≤ log T := log_le_log (by linarith) hTge
  -- `w ≥ 1`
  have hKe : exp 1 ≤ K := by
    have h1 : exp 1 * (2.25 * (n : ℝ) + 13) ≤ exp (2.25 * n + 13) := by
      have := add_one_le_exp (2.25 * (n : ℝ) + 12)
      rw [show (2.25 : ℝ) * n + 13 = 1 + (2.25 * n + 12) by ring, exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos 1).le
    have h2 : exp (2.25 * n + 13) ≤ K * (2.25 * n + 13) := by
      have hn1 : (1 : ℝ) ≤ n * √(n : ℝ) := by
        have : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by linarith)
        nlinarith
      have hK' : exp (2.25 * n + 13) * (n * √(n : ℝ)) ≤ K * (2.25 * n + 13) := by
        rw [hK, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        calc exp (2.25 * n + 13) * (n * √(n : ℝ)) * (((n : ℝ) + 3) * n * xi0 (n - 1) κ)
            = exp (2.25 * n + 13) * n * √(n : ℝ) * ((n : ℝ) + 3) * n * xi0 (n - 1) κ := by ring
          _ ≤ _ := hcore
          _ = _ := by ring
      calc exp (2.25 * n + 13) = exp (2.25 * n + 13) * 1 := (mul_one _).symm
        _ ≤ exp (2.25 * n + 13) * (n * √(n : ℝ)) :=
            mul_le_mul_of_nonneg_left hn1 (exp_pos _).le
        _ ≤ _ := hK'
    exact le_of_mul_le_mul_right (h1.trans h2) hT13
  have hw1 : 1 ≤ w := by
    have h1 : K ≤ K * W0 B D := le_mul_of_one_le_right hK0.le hW1
    have : exp 1 ≤ exp w := hKe.trans (h1.trans hew)
    exact exp_le_exp.mp this
  have hwlog : log K ≤ w - log w := by
    have hw0 : 0 < w := by linarith
    have h1 := log_le_log (by positivity) (hew.trans' (mul_le_mul_of_nonneg_left hww hK0.le))
    rw [log_mul hK0.ne' hw0.ne', log_exp] at h1
    linarith
  have hwT : T ≤ w := by
    by_contra h
    push Not at h
    have := sub_log_lt hw1 h
    linarith
  constructor
  · -- (6.2): `W₀ ≥ 2ℓ`
    have hW2 : 2 * ℓ ≤ W0 B D := by rw [hℓ]; rw [hw] at hwT; linarith
    have hC0pos : 0 < C0 n D := by linarith
    rw [div_le_iff₀ (by positivity)]
    have h1 : 0.99 * Cn n κ * C0 n D * D * (2 * ℓ) ≤ 0.99 * Cn n κ * C0 n D * D * W0 B D :=
      mul_le_mul_of_nonneg_left hW2 (by positivity)
    have h2 : 1.98 * Cn n κ * C0 n D * D * ℓ ≤ B * (n * xi0 (n - 1) κ) * ℓ := by
      have e1 : 1.98 * Cn n κ * C0 n D * D * ℓ = 0.99 * Cn n κ * C0 n D * D * (2 * ℓ) := by ring
      have e2 : 0.99 * Cn n κ * C0 n D * D * W0 B D = 0.99 * Cn n κ * C0 n D * W0 B D * D := by
        ring
      have e3 : B * (n * xi0 (n - 1) κ) * ℓ = n * B * xi0 (n - 1) κ * ℓ := by ring
      rw [e1, e3]; rw [e2] at h1; linarith
    exact le_of_mul_le_mul_right h2 hℓ0
  · rw [hw] at hwT; rw [hT] at hwT; linarith

end Matveev
