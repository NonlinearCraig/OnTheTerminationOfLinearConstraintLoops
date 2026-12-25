module

public import Matveev.Thm21Numerics

/-!
# The numerics of (6.2)–(6.3) ([M] §6)

Blueprint M6c7b1. From (6.1) and (5.2) for `n − 1` logarithms one gets `e^w/w ≥ K` for
`w = W₀ − 2 ln D`, `K = 1.5e·0.99·(4.4n + 7)C(n)/((n + 3)nξ₀(n − 1))`. Then `w ≥ T`,
`T = 2.25n + 1.5 ln n + 13`, as soon as `e^T/T ≤ K`. Since `T ≥ 2.25n + 13`, it suffices that
`e^{2.25n+13} n√n (n + 3) n ξ₀(n − 1) ≤ 1.5e·0.99·(4.4n + 7)(2.25n + 13)C(n)` (`w0_core`). This is
[M]'s "verified directly for small `n`, asymptotically for large `n`"; the log-margin is `≥ 0.14`
(at `n = 6`, κ = 1). Proof: the cases `n ≤ 9` numerically (`w0_base`), then induction on `n`
(`w0_step`): the ratio of the right side is `≥` that of the left side for `n ≥ 9`. The step
reduces to a polynomial inequality in `m = n − 9` with positive coefficients (`rat_step`).
-/

@[expose] public section

open Real

namespace Matveev

/-- The left side `e^{2.25n+13} n√n (n + 3) n ξ₀(n − 1)`. -/
noncomputable def w0L (n κ : ℕ) : ℝ :=
  exp (2.25 * n + 13) * n * √(n : ℝ) * ((n : ℝ) + 3) * n * xi0 (n - 1) κ

/-- The right side `1.5e·0.99·(4.4n + 7)(2.25n + 13)C(n)`. -/
noncomputable def w0R (n κ : ℕ) : ℝ :=
  1.5 * exp 1 * 0.99 * (4.4 * n + 7) * (2.25 * n + 13) * Cn n κ

/-- The rational step inequality (cleared denominators), `n = m + 9`. -/
lemma rat_step (m : ℕ) (κ : ℕ) (hκ : κ = 1 ∨ κ = 2) {n : ℝ} (hn : n = (m : ℝ) + 9) :
    (64 / 63 : ℝ) ^ 16 * 3.1 * (n + 1) ^ 2 * (2 * n + 1) * (n + 4) * n ^ κ *
        ((2 * n + 3) * (2 * n + 1 + 2 * κ) * (n + 2) * n ^ κ * ((4.4 * n + 7) * (2.25 * n + 13))) ≤
      4 * (2 * n + 4) * (4.4 * n + 11.4) * (2.25 * n + 15.25) * (2 * n + 3 + 2 * κ) * (n + 3) *
        (n + 1) ^ κ * (n ^ 2 * (n + 3) * (2 * n * (n - 1) ^ κ)) := by
  subst hn
  rw [← sub_nonneg]
  rcases hκ with rfl | rfl
  · push_cast; ring_nf; positivity
  · push_cast; ring_nf; positivity

/-- `e^{1/4} ≤ (64/63)^{16}`. -/
lemma exp_quarter_le : exp 0.25 ≤ (64 / 63 : ℝ) ^ 16 := by
  have h := exp_bound_div_one_sub_of_interval (x := 1 / 64) (by norm_num) (by norm_num)
  have e : exp 0.25 = exp (1 / 64) ^ 16 := by rw [← exp_natCast_mul]; norm_num
  rw [e]
  calc exp (1 / 64) ^ 16 ≤ (1 / (1 - 1 / 64)) ^ 16 := by gcongr
    _ = (64 / 63 : ℝ) ^ 16 := by norm_num

lemma exp_w0 (n : ℕ) : exp (2.25 * n + 13) = exp 1 ^ (2 * n + 13) * exp 0.25 ^ n := by
  rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]
  congr 1; push_cast; ring

/-- `√(n + 1)·2n ≤ √n·(2n + 1)`. -/
lemma sqrt_succ_le (n : ℝ) (hn : 0 ≤ n) : √(n + 1) * (2 * n) ≤ √n * (2 * n + 1) := by
  have h1 : √(n + 1) * (2 * n) = √((n + 1) * (2 * n) ^ 2) := by
    rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (by linarith)]
  have h2 : √n * (2 * n + 1) = √(n * (2 * n + 1) ^ 2) := by
    rw [Real.sqrt_mul hn, Real.sqrt_sq (by linarith)]
  rw [h1, h2]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- `ξ₀(n)(n − 1)^κ = 3.1 n^κ ξ₀(n − 1)` for `n ≥ 3`. -/
lemma xi0_succ_eq (n κ : ℕ) (hn : 3 ≤ n) :
    xi0 n κ * ((n : ℝ) - 1) ^ κ = 3.1 * (n : ℝ) ^ κ * xi0 (n - 1) κ := by
  have h1 : n - 1 ≠ 0 := by omega
  have h2 : n - 1 ≠ 1 := by omega
  have h3 : n ≠ 0 := by omega
  have h4 : n ≠ 1 := by omega
  have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  unfold xi0
  rw [ite_eq_right h3, ite_eq_right h4, ite_eq_right h1, ite_eq_right h2, hc]
  have : 3.1 ^ n = 3.1 * (3.1 : ℝ) ^ (n - 1) := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  rw [this]; ring

/-- `C(n + 1)(2n + 1 + 2κ)(n + 2)n^κ = C(n)·4e q^{n+2}(2n + 3 + 2κ)(n + 3)(n + 1)^κ`,
`q = (n + 2)/(n + 1)`. -/
lemma Cn_succ_eq (n κ : ℕ) (hn : 1 ≤ n) (hκ : 0 < κ) :
    Cn (n + 1) κ * ((2 * n + 1 + 2 * κ) * (n + 2) * (n : ℝ) ^ κ) =
      Cn n κ * (4 * exp 1 * (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 2) *
        (2 * n + 3 + 2 * κ) * (n + 3) * ((n : ℝ) + 1) ^ κ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have h4 : (4 * (((n + 1 : ℕ) : ℝ) + 1)) ^ (n + 1 + 1) =
      4 * ((n : ℝ) + 1) * (4 * ((n : ℝ) + 1)) ^ (n + 1) * (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 2) := by
    push_cast; rw [div_pow, mul_pow, mul_pow]; field_simp; ring
  have hκ0 : (κ : ℝ) ≠ 0 := by exact_mod_cast hκ.ne'
  have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  unfold Cn
  rw [h4, Nat.factorial_succ]
  push_cast
  simp only [div_pow, mul_pow]
  generalize (2 : ℝ) ^ κ = T
  generalize exp 1 ^ κ = Eκ
  generalize ((n : ℝ) + 1) ^ κ = N1
  generalize (n : ℝ) ^ κ = N0
  generalize (4 * ((n : ℝ) + 1)) ^ (n + 1) = F
  generalize (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 2) = Q
  field_simp
  ring

/-- `q^{n+2}(2n + 3) ≥ e(2n + 4)`, `q = (n + 2)/(n + 1)`. -/
lemma pow_succ_div_ge (n : ℕ) :
    exp 1 * (2 * n + 4) ≤ (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 2) * (2 * n + 3) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hq : (0 : ℝ) < ((n : ℝ) + 2) / ((n : ℝ) + 1) := by positivity
  have hx : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hlog := le_log_one_add_of_nonneg hx
  have e1 : 1 + 1 / ((n : ℝ) + 1) = ((n : ℝ) + 2) / ((n : ℝ) + 1) := by field_simp; ring
  have e2 : 2 * (1 / ((n : ℝ) + 1)) / (1 / ((n : ℝ) + 1) + 2) = 2 / (2 * n + 3) := by
    field_simp; ring
  rw [e1, e2] at hlog
  have h3 : (0 : ℝ) < 2 * n + 3 := by positivity
  -- `q^{n+2} ≥ exp(1 + 1/(2n + 3)) ≥ e(1 + 1/(2n + 3))`
  have hpow : exp (((n : ℝ) + 2) * (2 / (2 * n + 3))) ≤ (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 2) := by
    rw [← exp_log (pow_pos hq (n + 2)), log_pow]
    apply exp_le_exp.mpr
    push_cast
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  have e3 : ((n : ℝ) + 2) * (2 / (2 * n + 3)) = 1 + 1 / (2 * n + 3) := by field_simp; ring
  rw [e3, exp_add] at hpow
  have h5 : 1 + 1 / (2 * (n : ℝ) + 3) ≤ exp (1 / (2 * n + 3)) := by
    have := add_one_le_exp (1 / (2 * (n : ℝ) + 3)); linarith
  have h6 : exp 1 * (1 + 1 / (2 * (n : ℝ) + 3)) ≤
      (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 2) :=
    (mul_le_mul_of_nonneg_left h5 (exp_pos 1).le).trans hpow
  have e4 : exp 1 * (2 * n + 4) = exp 1 * (1 + 1 / (2 * (n : ℝ) + 3)) * (2 * n + 3) := by
    field_simp; ring
  rw [e4]
  exact mul_le_mul_of_nonneg_right h6 h3.le

/-- **The induction step** for `n ≥ 9`. -/
lemma w0_step (n κ : ℕ) (hκ : κ = 1 ∨ κ = 2) (hn : 9 ≤ n) (ih : w0L n κ ≤ w0R n κ) :
    w0L (n + 1) κ ≤ w0R (n + 1) κ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  set r : ℝ := ((m + 9 : ℕ) : ℝ) with hr
  have hr9 : r = (m : ℝ) + 9 := by rw [hr]; push_cast; ring
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hr0 : 0 < r := by rw [hr9]; linarith
  have hr1 : 0 < r - 1 := by rw [hr9]; linarith
  have hc1 : ((m + 9 + 1 : ℕ) : ℝ) = r + 1 := by rw [hr]; push_cast; ring
  have hsub : m + 9 + 1 - 1 = m + 9 := by omega
  have hκ0 : 0 < κ := by rcases hκ with h | h <;> omega
  -- abbreviations
  set X := exp (2.25 * r + 13) * √r * xi0 (m + 9 - 1) κ with hX
  set Y := 1.5 * exp 1 * 0.99 * Cn (m + 9) κ with hY
  have hX0 : 0 ≤ X := by
    have := xi0_pos (m + 9 - 1) κ hκ; positivity
  have hCn0 : 0 ≤ Cn (m + 9) κ := Cn_nonneg _ _
  have hY0 : 0 ≤ Y := by positivity
  set a := 2 * r * (r - 1) ^ κ with ha
  set b := (2 * r + 3) * (2 * r + 1 + 2 * κ) * (r + 2) * r ^ κ with hb
  set c := r ^ 2 * (r + 3) with hc
  set u := (4.4 * r + 7) * (2.25 * r + 13) with hu
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hc0 : 0 < c := by positivity
  set LN := (64 / 63 : ℝ) ^ 16 * 3.1 * (r + 1) ^ 2 * (2 * r + 1) * (r + 4) * r ^ κ with hLN
  set RN := 4 * (2 * r + 4) * (4.4 * r + 11.4) * (2.25 * r + 15.25) * (2 * r + 3 + 2 * κ) *
    (r + 3) * (r + 1) ^ κ with hRN
  have hrat : LN * (b * u) ≤ RN * (c * a) := by
    have := rat_step m κ hκ hr9
    rw [hLN, hb, hu, hRN, hc, ha]
    linarith
  -- the induction hypothesis: `Xc ≤ Yu`
  have hih : X * c ≤ Y * u := by
    have e1 : w0L (m + 9) κ = X * c := by rw [w0L, hX, hc, ← hr]; ring
    have e2 : w0R (m + 9) κ = Y * u := by rw [w0R, hY, hu, ← hr]; ring
    rw [← e1, ← e2]; exact ih
  -- the left side at `n + 1`
  have hA : w0L (m + 9 + 1) κ * a ≤ exp 1 ^ 2 * X * LN := by
    have hE : exp (2.25 * (r + 1) + 13) ≤ exp (2.25 * r + 13) * (exp 1 ^ 2 * (64 / 63 : ℝ) ^ 16) := by
      have : exp (2.25 * (r + 1) + 13) = exp (2.25 * r + 13) * (exp 1 ^ 2 * exp 0.25) := by
        rw [← exp_natCast_mul, ← exp_add, ← exp_add]; congr 1; push_cast; ring
      rw [this]
      gcongr
      exact exp_quarter_le
    have hs := sqrt_succ_le r hr0.le
    have hxi := xi0_succ_eq (m + 9) κ (by omega)
    rw [← hr] at hxi
    unfold w0L
    rw [hc1, hsub]
    -- assemble
    have hxi0 : 0 ≤ xi0 (m + 9 - 1) κ := (xi0_pos _ κ hκ).le
    have hxin : 0 ≤ xi0 (m + 9) κ := (xi0_pos _ κ hκ).le
    calc exp (2.25 * (r + 1) + 13) * (r + 1) * √(r + 1) * (r + 1 + 3) * (r + 1) * xi0 (m + 9) κ *
          (2 * r * (r - 1) ^ κ)
        = exp (2.25 * (r + 1) + 13) * (r + 1) * (r + 1 + 3) * (r + 1) *
            (√(r + 1) * (2 * r)) * (xi0 (m + 9) κ * (r - 1) ^ κ) := by ring
      _ ≤ exp (2.25 * r + 13) * (exp 1 ^ 2 * (64 / 63 : ℝ) ^ 16) * (r + 1) * (r + 1 + 3) *
            (r + 1) * (√r * (2 * r + 1)) * (3.1 * r ^ κ * xi0 (m + 9 - 1) κ) := by
          rw [hxi]
          gcongr
      _ = exp 1 ^ 2 * X * LN := by rw [hX, hLN]; ring
  -- the right side at `n + 1`
  have hB : exp 1 ^ 2 * Y * RN ≤ w0R (m + 9 + 1) κ * b := by
    have hC := Cn_succ_eq (m + 9) κ (by omega) hκ0
    have hq := pow_succ_div_ge (m + 9)
    rw [← hr] at hC hq
    unfold w0R
    rw [hc1]
    calc exp 1 ^ 2 * Y * RN
        = 1.5 * exp 1 * 0.99 * (4.4 * (r + 1) + 7) * (2.25 * (r + 1) + 13) * Cn (m + 9) κ *
            (4 * exp 1 * (2 * r + 3 + 2 * κ) * (r + 3) * (r + 1) ^ κ) * (exp 1 * (2 * r + 4)) := by
          rw [hY, hRN]; ring
      _ ≤ 1.5 * exp 1 * 0.99 * (4.4 * (r + 1) + 7) * (2.25 * (r + 1) + 13) * Cn (m + 9) κ *
            (4 * exp 1 * (2 * r + 3 + 2 * κ) * (r + 3) * (r + 1) ^ κ) *
            (((r + 2) / (r + 1)) ^ (m + 9 + 2) * (2 * r + 3)) := by
          gcongr
      _ = 1.5 * exp 1 * 0.99 * (4.4 * (r + 1) + 7) * (2.25 * (r + 1) + 13) *
            (Cn (m + 9) κ * (4 * exp 1 * ((r + 2) / (r + 1)) ^ (m + 9 + 2) *
              (2 * r + 3 + 2 * κ) * (r + 3) * (r + 1) ^ κ)) * (2 * r + 3) := by ring
      _ = 1.5 * exp 1 * 0.99 * (4.4 * (r + 1) + 7) * (2.25 * (r + 1) + 13) *
            (Cn (m + 9 + 1) κ * ((2 * r + 1 + 2 * κ) * (r + 2) * r ^ κ)) * (2 * r + 3) := by
          rw [hC]
      _ = 1.5 * exp 1 * 0.99 * (4.4 * (r + 1) + 7) * (2.25 * (r + 1) + 13) *
            Cn (m + 9 + 1) κ * b := by rw [hb]; ring
  have hLN0 : 0 ≤ LN := by positivity
  have key : w0L (m + 9 + 1) κ * (a * b * c) ≤ w0R (m + 9 + 1) κ * (a * b * c) := by
    calc w0L (m + 9 + 1) κ * (a * b * c) = (w0L (m + 9 + 1) κ * a) * (b * c) := by ring
      _ ≤ (exp 1 ^ 2 * X * LN) * (b * c) := mul_le_mul_of_nonneg_right hA (by positivity)
      _ = exp 1 ^ 2 * LN * b * (X * c) := by ring
      _ ≤ exp 1 ^ 2 * LN * b * (Y * u) := mul_le_mul_of_nonneg_left hih (by positivity)
      _ = exp 1 ^ 2 * Y * (LN * (b * u)) := by ring
      _ ≤ exp 1 ^ 2 * Y * (RN * (c * a)) := mul_le_mul_of_nonneg_left hrat (by positivity)
      _ = (exp 1 ^ 2 * Y * RN) * (c * a) := by ring
      _ ≤ (w0R (m + 9 + 1) κ * b) * (c * a) := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = w0R (m + 9 + 1) κ * (a * b * c) := by ring
  exact le_of_mul_le_mul_right key (by positivity)

/-- `√x ≤ s` from `x ≤ s²`. -/
lemma sqrt_le_of_le_sq {x s : ℝ} (hs : 0 ≤ s) (h : x ≤ s ^ 2) : √x ≤ s :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hs)

/-- The base cases reduce to rational inequalities, via `e ∈ (2.7182818283, 2.7182818286)`,
`e^{1/4} ≤ (64/63)^{16}` and `√n ≤ s`. -/
lemma w0_of_bounds (n κ : ℕ) (hκ : κ = 1 ∨ κ = 2) {s : ℝ} (hs : √(n : ℝ) ≤ s)
    (hnum : (2.7182818286 : ℝ) ^ (2 * n + 13) * ((64 / 63 : ℝ) ^ 16) ^ n * n * s * ((n : ℝ) + 3) *
        n * xi0 (n - 1) κ ≤
      1.5 * 2.7182818283 * 0.99 * (4.4 * n + 7) * (2.25 * n + 13) *
        (16 / ((n.factorial : ℝ) * κ) * (2.7182818283 : ℝ) ^ n * (2 * n + 1 + 2 * κ) * (n + 2) *
          (4 * ((n : ℝ) + 1)) ^ (n + 1) * (2.7182818283 * n / 2) ^ κ)) :
    w0L n κ ≤ w0R n κ := by
  have he_u := exp_one_lt_d9
  have he_l := exp_one_gt_d9
  have hq := exp_quarter_le
  have hxi := (xi0_pos (n - 1) κ hκ).le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hL : w0L n κ ≤ (2.7182818286 : ℝ) ^ (2 * n + 13) * ((64 / 63 : ℝ) ^ 16) ^ n * n * s *
      ((n : ℝ) + 3) * n * xi0 (n - 1) κ := by
    unfold w0L
    rw [exp_w0]
    gcongr
  have hR : 1.5 * 2.7182818283 * 0.99 * (4.4 * n + 7) * (2.25 * n + 13) *
      (16 / ((n.factorial : ℝ) * κ) * (2.7182818283 : ℝ) ^ n * (2 * n + 1 + 2 * κ) * (n + 2) *
        (4 * ((n : ℝ) + 1)) ^ (n + 1) * (2.7182818283 * n / 2) ^ κ) ≤ w0R n κ := by
    unfold w0R Cn
    gcongr
  linarith

/-- **The base cases** `2 ≤ n ≤ 9`. -/
lemma w0_base (n κ : ℕ) (hκ : κ = 1 ∨ κ = 2) (h2 : 2 ≤ n) (h9 : n ≤ 9) : w0L n κ ≤ w0R n κ := by
  interval_cases n
  · refine w0_of_bounds 2 κ hκ (s := 1.4143) (sqrt_le_of_le_sq (by norm_num) (by norm_num)) ?_
    rcases hκ with rfl | rfl <;> norm_num [xi0, Nat.factorial]
  · refine w0_of_bounds 3 κ hκ (s := 1.7321) (sqrt_le_of_le_sq (by norm_num) (by norm_num)) ?_
    rcases hκ with rfl | rfl <;> norm_num [xi0, Nat.factorial]
  · refine w0_of_bounds 4 κ hκ (s := 2) (sqrt_le_of_le_sq (by norm_num) (by norm_num)) ?_
    rcases hκ with rfl | rfl <;> norm_num [xi0, Nat.factorial]
  · refine w0_of_bounds 5 κ hκ (s := 2.2361) (sqrt_le_of_le_sq (by norm_num) (by norm_num)) ?_
    rcases hκ with rfl | rfl <;> norm_num [xi0, Nat.factorial]
  · refine w0_of_bounds 6 κ hκ (s := 2.4495) (sqrt_le_of_le_sq (by norm_num) (by norm_num)) ?_
    rcases hκ with rfl | rfl <;> norm_num [xi0, Nat.factorial]
  · refine w0_of_bounds 7 κ hκ (s := 2.6458) (sqrt_le_of_le_sq (by norm_num) (by norm_num)) ?_
    rcases hκ with rfl | rfl <;> norm_num [xi0, Nat.factorial]
  · refine w0_of_bounds 8 κ hκ (s := 2.8285) (sqrt_le_of_le_sq (by norm_num) (by norm_num)) ?_
    rcases hκ with rfl | rfl <;> norm_num [xi0, Nat.factorial]
  · refine w0_of_bounds 9 κ hκ (s := 3) (sqrt_le_of_le_sq (by norm_num) (by norm_num)) ?_
    rcases hκ with rfl | rfl <;> norm_num [xi0, Nat.factorial]

lemma w0_ge_nine (κ : ℕ) (hκ : κ = 1 ∨ κ = 2) : ∀ n, 9 ≤ n → w0L n κ ≤ w0R n κ := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact w0_base 9 κ hκ (by norm_num) le_rfl
  | succ k hk ih => exact w0_step k κ hκ hk ih

/-- **The numerical core of (6.2)–(6.3)**, for all `n ≥ 2`. -/
theorem w0_core (n κ : ℕ) (hκ : κ = 1 ∨ κ = 2) (hn : 2 ≤ n) : w0L n κ ≤ w0R n κ := by
  rcases le_or_gt n 9 with h | h
  · exact w0_base n κ hκ hn h
  · exact w0_ge_nine κ hκ n h.le

end Matveev
