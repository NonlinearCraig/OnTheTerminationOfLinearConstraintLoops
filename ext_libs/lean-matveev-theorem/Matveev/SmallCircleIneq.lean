module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Product inequalities for [M] Lemma 16.1 (16.3)

Blueprint `docs/blueprint/small-circle.md`. With `lo a b s = ∏_{m<a}((m+1)² − s²)·∏_{a≤m<b}(m+1−s)`
(the lower bound for `|P(ξ)|/(r δ^{X−1})` on a small circle, `s = r/δ`, `a ≤ b`, `a + b = X − 1`):

* `F_le`: `2 ∏_{m<a+b}(m + 1 + 2s) ≤ e^{a+b+1} lo a b s` for `0 ≤ s ≤ ½`, `(a, b) ≠ (0, 1)`.
  Induction: one step in `b` (for `b ≥ 1`) and one diagonal step `(a, a) → (a+1, a+1)` (for
  `a ≥ 1`) each multiply the left side by at most the factor on the right.
* `G_le`: `2 ((a+b+1)/(2e))^{a+b+1} ≤ lo a b ½`. The step in `b` uses `(1+1/X)^X ≤ e`; the
  diagonal uses Robbins' bound `(x+½) log(1+1/x) ≤ 1 + 1/(12x(x+1))` at half-integers `x`.
-/

@[expose] public section

open Finset Real

namespace Matveev

namespace SmallCircle

/-- `lo a b s = ∏_{m<a}((m+1)² − s²) · ∏_{a≤m<b}(m+1−s)`. -/
noncomputable def lo (a b : ℕ) (s : ℝ) : ℝ :=
  (∏ m ∈ range a, (((m : ℝ) + 1) ^ 2 - s ^ 2)) * ∏ m ∈ Ico a b, ((m : ℝ) + 1 - s)

lemma lo_succ_right {a b : ℕ} (hab : a ≤ b) (s : ℝ) :
    lo a (b + 1) s = lo a b s * ((b : ℝ) + 1 - s) := by
  unfold lo; rw [prod_Ico_succ_top hab]; ring

lemma lo_diag_succ (a : ℕ) (s : ℝ) :
    lo (a + 1) (a + 1) s = lo a a s * (((a : ℝ) + 1) ^ 2 - s ^ 2) := by
  unfold lo; simp [prod_range_succ]

lemma lo_nonneg {a b : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) : 0 ≤ lo a b s := by
  unfold lo
  refine mul_nonneg (prod_nonneg fun m _ ↦ ?_) (prod_nonneg fun m _ ↦ ?_)
  · have : (0 : ℝ) ≤ m := m.cast_nonneg; nlinarith
  · have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith

lemma exp_one_gt : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9

/-! ### `F` -/

/-- One step in `b`. -/
lemma F_step {a b : ℕ} (hab : a ≤ b) (hb : 1 ≤ b) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2)
    (h : 2 * ∏ m ∈ range (a + b), ((m : ℝ) + 1 + 2 * s) ≤ exp 1 ^ (a + b + 1) * lo a b s) :
    2 * ∏ m ∈ range (a + (b + 1)), ((m : ℝ) + 1 + 2 * s) ≤
      exp 1 ^ (a + (b + 1) + 1) * lo a (b + 1) s := by
  rw [show a + (b + 1) = a + b + 1 by omega, prod_range_succ, lo_succ_right hab, pow_succ]
  have he := exp_one_gt
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hfac : ((a + b : ℕ) : ℝ) + 1 + 2 * s ≤ exp 1 * ((b : ℝ) + 1 - s) := by
    push_cast; nlinarith
  have hP : 0 ≤ ∏ m ∈ range (a + b), ((m : ℝ) + 1 + 2 * s) :=
    prod_nonneg fun m _ ↦ by positivity
  have hlo := lo_nonneg (a := a) (b := b) hs0 (by linarith)
  calc 2 * ((∏ m ∈ range (a + b), ((m : ℝ) + 1 + 2 * s)) * (((a + b : ℕ) : ℝ) + 1 + 2 * s))
      = (2 * ∏ m ∈ range (a + b), ((m : ℝ) + 1 + 2 * s)) * (((a + b : ℕ) : ℝ) + 1 + 2 * s) := by
        ring
    _ ≤ (exp 1 ^ (a + b + 1) * lo a b s) * (exp 1 * ((b : ℝ) + 1 - s)) :=
        mul_le_mul h hfac (by positivity) (by positivity)
    _ = _ := by ring

/-- The diagonal step `(a, a) → (a+1, a+1)`. -/
lemma F_diag_step {a : ℕ} (ha : 1 ≤ a) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2)
    (h : 2 * ∏ m ∈ range (a + a), ((m : ℝ) + 1 + 2 * s) ≤ exp 1 ^ (a + a + 1) * lo a a s) :
    2 * ∏ m ∈ range ((a + 1) + (a + 1)), ((m : ℝ) + 1 + 2 * s) ≤
      exp 1 ^ ((a + 1) + (a + 1) + 1) * lo (a + 1) (a + 1) s := by
  rw [show (a + 1) + (a + 1) = a + a + 1 + 1 by omega, prod_range_succ, prod_range_succ,
    lo_diag_succ, pow_succ, pow_succ]
  have he := exp_one_gt
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have he2 : (7.29 : ℝ) ≤ exp 1 * exp 1 := by nlinarith
  have hfac : (((a + a : ℕ) : ℝ) + 1 + 2 * s) * (((a + a + 1 : ℕ) : ℝ) + 1 + 2 * s) ≤
      exp 1 * exp 1 * (((a : ℝ) + 1) ^ 2 - s ^ 2) := by
    push_cast
    have h1 : (2 * (a : ℝ) + 1 + 2 * s) * (2 * a + 2 + 2 * s) ≤ (2 * a + 2) * (2 * a + 3) := by
      nlinarith
    have h2 : (7.29 : ℝ) * (((a : ℝ) + 1) ^ 2 - 1 / 4) ≤ exp 1 * exp 1 * ((a + 1) ^ 2 - s ^ 2) := by
      have : ((a : ℝ) + 1) ^ 2 - 1 / 4 ≤ (a + 1) ^ 2 - s ^ 2 := by nlinarith
      have : (0 : ℝ) ≤ (a + 1) ^ 2 - 1 / 4 := by nlinarith
      nlinarith
    nlinarith
  have hP : 0 ≤ ∏ m ∈ range (a + a), ((m : ℝ) + 1 + 2 * s) :=
    prod_nonneg fun m _ ↦ by positivity
  have hlo := lo_nonneg (a := a) (b := a) hs0 (by linarith)
  calc 2 * ((∏ m ∈ range (a + a), ((m : ℝ) + 1 + 2 * s)) * (((a + a : ℕ) : ℝ) + 1 + 2 * s) *
        (((a + a + 1 : ℕ) : ℝ) + 1 + 2 * s))
      = (2 * ∏ m ∈ range (a + a), ((m : ℝ) + 1 + 2 * s)) *
        ((((a + a : ℕ) : ℝ) + 1 + 2 * s) * (((a + a + 1 : ℕ) : ℝ) + 1 + 2 * s)) := by ring
    _ ≤ (exp 1 ^ (a + a + 1) * lo a a s) * (exp 1 * exp 1 * (((a : ℝ) + 1) ^ 2 - s ^ 2)) :=
        mul_le_mul h hfac (by positivity) (by positivity)
    _ = _ := by ring

lemma F_diag {a : ℕ} (ha : 1 ≤ a) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) :
    2 * ∏ m ∈ range (a + a), ((m : ℝ) + 1 + 2 * s) ≤ exp 1 ^ (a + a + 1) * lo a a s := by
  induction a, ha using Nat.le_induction with
  | base =>
    have he := exp_one_gt
    have he3 : (19.6 : ℝ) ≤ exp 1 ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) he.le 3]
    simp [lo, prod_range_succ]
    norm_num
    rw [show exp 3 = exp 1 ^ 3 by rw [← exp_natCast_mul]; norm_num]
    have h1 : 2 * ((1 + 2 * s) * (2 + 2 * s)) ≤ 12 := by nlinarith
    have h2 : (3 / 4 : ℝ) ≤ 1 - s ^ 2 := by nlinarith
    nlinarith
  | succ a ha ih => exact F_diag_step ha hs0 hs ih

/-- **`F ≤ 1`**: `2 ∏_{m<a+b}(m+1+2s) ≤ e^{a+b+1} lo a b s` for `a ≤ b`, `(a, b) ≠ (0, 1)`. -/
theorem F_le {a b : ℕ} (hab : a ≤ b) (h01 : ¬ (a = 0 ∧ b = 1)) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ 1 / 2) :
    2 * ∏ m ∈ range (a + b), ((m : ℝ) + 1 + 2 * s) ≤ exp 1 ^ (a + b + 1) * lo a b s := by
  have he := exp_one_gt
  have he3 : (19.6 : ℝ) ≤ exp 1 ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) he.le 3]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · -- `a = 0`: `b = 0` or `b ≥ 2`
    rcases Nat.lt_or_ge b 2 with hb | hb
    · have : b = 0 := by omega
      subst this
      simp [lo]
      nlinarith
    · induction b, hb using Nat.le_induction with
      | base =>
        simp [lo, prod_range_succ]
        norm_num
        rw [show exp 3 = exp 1 ^ 3 by rw [← exp_natCast_mul]; norm_num]
        have h1 : 2 * ((1 + 2 * s) * (2 + 2 * s)) ≤ 12 := by nlinarith
        have h2 : (3 / 4 : ℝ) ≤ (1 - s) * (2 - s) := by nlinarith
        nlinarith
      | succ b hb ih => exact F_step (Nat.zero_le _) (by omega) hs0 hs (ih (by omega) (by omega))
  · induction b, hab using Nat.le_induction with
    | base => exact F_diag ha hs0 hs
    | succ b hb ih => exact F_step hb (by omega) hs0 hs (ih (by omega))

/-! ### `G` -/

/-- **Robbins' bound** for real `x > 0`: `(x + ½) log(1 + 1/x) ≤ 1 + 1/(12x(x+1))`. -/
lemma robbins {x : ℝ} (hx : 0 < x) :
    (x + 1 / 2) * log (1 + x⁻¹) ≤ 1 + 1 / (12 * x * (x + 1)) := by
  set r := (1 / (2 * x + 1)) ^ 2 with hr
  have hy0 : 0 < 1 / (2 * x + 1) := by positivity
  have hy1 : 1 / (2 * x + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr]; nlinarith
  have hS : HasSum (fun k : ℕ ↦ r ^ k / (2 * k + 1)) ((x + 1 / 2) * log (1 + x⁻¹)) := by
    convert (hasSum_log_one_add_inv hx).mul_left (x + 1 / 2) using 1
    ext k
    rw [hr, ← pow_mul, pow_succ]
    field_simp
  have h1 := (hasSum_nat_add_iff' 1).mpr hS
  simp only [range_one, sum_singleton, pow_zero, Nat.cast_zero, mul_zero, zero_add,
    div_one] at h1
  have hgeo : HasSum (fun k : ℕ ↦ r ^ (k + 1) / 3) (r / (1 - r) / 3) := by
    have := ((hasSum_geometric_of_lt_one hr0 hr1).mul_left r).div_const 3
    convert this using 1
    · ext k; rw [pow_succ]; ring
    · field_simp
  have hle := hasSum_le (fun k ↦ ?_) h1 hgeo
  · have hrr : r / (1 - r) / 3 = 1 / (12 * x * (x + 1)) := by
      have h1r : 1 - r = 4 * x * (x + 1) / (2 * x + 1) ^ 2 := by
        rw [hr]; field_simp; ring
      rw [h1r, hr]
      field_simp; norm_num
    linarith
  · have : (3 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [k.cast_nonneg (α := ℝ)]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) this

/-- `(1 + 2/u)^{u+1} ≤ e^{2 + 2/(3u(u+2))}`, from `robbins` at `x = u/2`. -/
lemma pow_robbins {u : ℝ} (hu : 0 < u) (n : ℕ) (hn : (n : ℝ) = u + 1) :
    ((u + 2) / u) ^ n ≤ exp (2 + 2 / (3 * u * (u + 2))) := by
  have h := robbins (x := u / 2) (by positivity)
  have e1 : 1 + (u / 2)⁻¹ = (u + 2) / u := by field_simp
  rw [e1] at h
  have hpos : 0 < (u + 2) / u := by positivity
  rw [← exp_log (pow_pos hpos n), Real.log_pow, hn]
  apply exp_le_exp.mpr
  have e2 : 1 / (12 * (u / 2) * (u / 2 + 1)) = 1 / (3 * u * (u + 2)) := by field_simp; ring
  rw [e2] at h
  have : (u + 1) * log ((u + 2) / u) = 2 * ((u / 2 + 1 / 2) * log ((u + 2) / u)) := by ring
  rw [this]
  have : 2 / (3 * u * (u + 2)) = 2 * (1 / (3 * u * (u + 2))) := by ring
  linarith

/-- `g u = (u/(2e))^u`. -/
noncomputable def g (u : ℕ) : ℝ := ((u : ℝ) / (2 * exp 1)) ^ u

lemma g_pos {u : ℕ} (hu : 0 < u) : 0 < g u := by unfold g; positivity

/-- The diagonal: `2 g(2a+1) ≤ e^{−2/3 − 1/(3(2a+1))} lo a a ½`. -/
lemma G_diag (a : ℕ) :
    2 * g (2 * a + 1) ≤ exp (-(2 / 3) - 1 / (3 * (2 * (a : ℝ) + 1))) * lo a a (1 / 2) := by
  induction a with
  | zero =>
    simp only [g, lo, zero_add, pow_one, Nat.cast_one, CharP.cast_eq_zero,
      mul_zero, range_zero, prod_empty, Ico_self, mul_one]
    rw [show -(2 / 3 : ℝ) - 1 / 3 = -1 by norm_num, exp_neg]
    apply le_of_eq
    field_simp
  | succ a ih =>
    set u : ℝ := 2 * (a : ℝ) + 1 with hu
    have hu0 : 0 < u := by positivity
    have hcast : ((2 * (a + 1) + 1 : ℕ) : ℝ) = u + 2 := by push_cast; ring
    have hcast' : ((2 * a + 1 : ℕ) : ℝ) = u := by push_cast; ring
    -- `g(u+2) = g(u) · ((u+2)/u)^{u+1} · (u+2)/(4e²) · ... `
    have hg : g (2 * (a + 1) + 1) * 4 = g (2 * a + 1) * (((u + 2) / u) ^ (2 * a + 2) *
        (u * (u + 2)) * exp (-2)) := by
      unfold g
      rw [hcast, hcast', show 2 * (a + 1) + 1 = (2 * a + 2) + 1 by ring, pow_succ,
        show 2 * a + 1 = (2 * a + 2) - 1 by omega]
      rw [show (u + 2) / (2 * exp 1) = (u + 2) / u * (u / (2 * exp 1)) by field_simp, mul_pow]
      have hpos : 0 < u / (2 * exp 1) := by positivity
      rw [show (u / (2 * exp 1)) ^ (2 * a + 2) = (u / (2 * exp 1)) ^ (2 * a + 2 - 1) *
          (u / (2 * exp 1)) by rw [← pow_succ]; congr 1]
      rw [exp_neg, show exp 2 = exp 1 * exp 1 by rw [← exp_add, one_add_one_eq_two]]
      field_simp
      ring
    have hR := pow_robbins hu0 (2 * a + 2) (by push_cast; ring)
    have hlo : lo (a + 1) (a + 1) (1 / 2) = lo a a (1 / 2) * (u * (u + 2) / 4) := by
      rw [lo_diag_succ, hu]; ring
    rw [hlo]
    have hg0 : 0 ≤ g (2 * a + 1) := (g_pos (by omega)).le
    have hexp : exp (-(2 / 3) - 1 / (3 * (2 * ((a + 1 : ℕ) : ℝ) + 1))) =
        exp (-(2 / 3) - 1 / (3 * u)) * exp (2 / (3 * u * (u + 2))) * exp (-2) * exp 2 := by
      rw [← exp_add, ← exp_add, ← exp_add]
      congr 1
      push_cast
      have : (2 * ((a : ℝ) + 1) + 1) = u + 2 := by rw [hu]; ring
      rw [this]
      field_simp
      ring
    rw [hexp]
    have hq : 0 ≤ ((u + 2) / u) ^ (2 * a + 2) := by positivity
    calc 2 * g (2 * (a + 1) + 1)
        = (2 * g (2 * a + 1)) * (((u + 2) / u) ^ (2 * a + 2) * (u * (u + 2)) * exp (-2)) / 4 := by
          rw [mul_assoc, mul_div_assoc, ← hg]; ring
      _ ≤ (exp (-(2 / 3) - 1 / (3 * u)) * lo a a (1 / 2)) *
          (exp (2 + 2 / (3 * u * (u + 2))) * (u * (u + 2)) * exp (-2)) / 4 := by
          have hlo0 := lo_nonneg (a := a) (b := a) (s := 1 / 2) (by norm_num) (by norm_num)
          apply div_le_div_of_nonneg_right _ (by norm_num)
          apply mul_le_mul ih _ (by positivity) (mul_nonneg (exp_pos _).le hlo0)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR (by positivity))
            (exp_pos _).le
      _ = _ := by
          rw [exp_add]
          ring

/-- One step in `b` for `G`, valid for `a ≤ b` with factor `κ = (a+b+2)/(2b+1)`. -/
lemma G_step {a b : ℕ} (_hab : a ≤ b) :
    2 * g (a + (b + 1) + 1) * (2 * (b : ℝ) + 1) ≤
      2 * g (a + b + 1) * ((b : ℝ) + 1 - 1 / 2) * (a + b + 2) := by
  unfold g
  set X : ℝ := ((a + b + 1 : ℕ) : ℝ) with hX
  have hX0 : 0 < X := by rw [hX]; positivity
  have hcX : ((a + (b + 1) + 1 : ℕ) : ℝ) = X + 1 := by rw [hX]; push_cast; ring
  rw [hcX, show a + (b + 1) + 1 = (a + b + 1) + 1 by ring, pow_succ]
  -- `((X+1)/(2e))^X ≤ e·(X/(2e))^X`
  have h1 : ((X + 1) / (2 * exp 1)) ^ (a + b + 1) ≤ exp 1 * (X / (2 * exp 1)) ^ (a + b + 1) := by
    rw [show (X + 1) / (2 * exp 1) = (1 + 1 / X) * (X / (2 * exp 1)) by field_simp, mul_pow]
    gcongr
    calc (1 + 1 / X) ^ (a + b + 1) ≤ exp (1 / X) ^ (a + b + 1) := by
          gcongr; linarith [add_one_le_exp (1 / X)]
      _ = exp 1 := by
          rw [← exp_natCast_mul, ← hX, mul_one_div_cancel hX0.ne']
  have hb : (0 : ℝ) ≤ b := b.cast_nonneg
  have hXe : (X + 1) / (2 * exp 1) * (2 * (b : ℝ) + 1) = (a + b + 2) * ((b : ℝ) + 1 - 1 / 2) /
      exp 1 := by rw [hX]; push_cast; field_simp; ring
  have hg0 : 0 ≤ (X / (2 * exp 1)) ^ (a + b + 1) := by positivity
  calc 2 * (((X + 1) / (2 * exp 1)) ^ (a + b + 1) * ((X + 1) / (2 * exp 1))) * (2 * (b : ℝ) + 1)
      = 2 * ((X + 1) / (2 * exp 1)) ^ (a + b + 1) * ((X + 1) / (2 * exp 1) * (2 * (b : ℝ) + 1)) := by
        ring
    _ ≤ 2 * (exp 1 * (X / (2 * exp 1)) ^ (a + b + 1)) *
        ((a + b + 2) * ((b : ℝ) + 1 - 1 / 2) / exp 1) := by
        rw [hXe]
        have hnn : 0 ≤ ((a : ℝ) + b + 2) * ((b : ℝ) + 1 - 1 / 2) / exp 1 :=
          div_nonneg (mul_nonneg (by positivity) (by linarith)) (exp_pos 1).le
        exact mul_le_mul_of_nonneg_right (by linarith) hnn
    _ = _ := by field_simp

/-- **`G ≤ 1`**: `2 ((a+b+1)/(2e))^{a+b+1} ≤ lo a b ½` for `a ≤ b`. -/
theorem G_le {a b : ℕ} (hab : a ≤ b) : 2 * g (a + b + 1) ≤ lo a b (1 / 2) := by
  have hdiag := G_diag a
  have hlo0 : ∀ b, 0 ≤ lo a b (1 / 2) := fun b ↦ lo_nonneg (by norm_num) (by norm_num)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hexp : exp (-(2 / 3) - 1 / (3 * (2 * (a : ℝ) + 1))) ≤ 1 := by
      rw [exp_le_one_iff]
      have : 0 ≤ 1 / (3 * (2 * (a : ℝ) + 1)) := by positivity
      linarith
    rw [show a + a + 1 = 2 * a + 1 by ring]
    nlinarith [hlo0 a]
  -- `b ≥ a + 1`: first `(a, a+1)`, then steps
  have hfirst : 2 * g (a + (a + 1) + 1) ≤ lo a (a + 1) (1 / 2) := by
    have hs := G_step (le_refl a)
    rw [lo_succ_right (le_refl a)]
    set u : ℝ := 2 * (a : ℝ) + 1 with hu
    have hu1 : 1 ≤ u := by rw [hu]; linarith [a.cast_nonneg (α := ℝ)]
    -- `κ = (2a+2)/(2a+1) ≤ e^{1/u}` and `e^{−2/3 − 1/(3u)} e^{1/u} ≤ 1`
    have hκ : ((a : ℝ) + a + 2) ≤ exp (1 / u) * (2 * (a : ℝ) + 1) := by
      have := add_one_le_exp (1 / u)
      have h' : (a : ℝ) + a + 2 = (1 / u + 1) * u := by rw [hu]; field_simp; ring
      rw [h', ← hu]
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have hE : exp (-(2 / 3) - 1 / (3 * u)) * exp (1 / u) ≤ 1 := by
      rw [← exp_add, exp_le_one_iff]
      have : 1 / u ≤ 1 := by rw [div_le_one (by linarith)]; exact hu1
      have : 1 / (3 * u) = (1 / u) / 3 := by field_simp
      linarith
    have hdiag' : 2 * g (2 * a + 1) ≤ exp (-(2 / 3) - 1 / (3 * u)) * lo a a (1 / 2) := hdiag
    have hc : ((a : ℝ) + 1 - 1 / 2) = u / 2 := by rw [hu]; ring
    rw [show a + a + 1 = 2 * a + 1 by ring] at hs
    rw [hc] at hs ⊢
    have hg0 : 0 ≤ 2 * g (2 * a + 1) := by have := g_pos (u := 2 * a + 1) (by omega); linarith
    have hlo := hlo0 a
    have hu0 : 0 < 2 * (a : ℝ) + 1 := by linarith
    -- combine
    have key : 2 * g (a + (a + 1) + 1) * (2 * (a : ℝ) + 1) ≤
        lo a a (1 / 2) * (u / 2) * (2 * (a : ℝ) + 1) := by
      calc 2 * g (a + (a + 1) + 1) * (2 * (a : ℝ) + 1)
          ≤ 2 * g (2 * a + 1) * (u / 2) * ((a : ℝ) + a + 2) := by
            have : ((a : ℝ) + a + 2) = (a + a + 2 : ℝ) := rfl
            linarith
        _ ≤ (exp (-(2 / 3) - 1 / (3 * u)) * lo a a (1 / 2)) * (u / 2) *
            (exp (1 / u) * (2 * (a : ℝ) + 1)) := by
            gcongr
        _ = (exp (-(2 / 3) - 1 / (3 * u)) * exp (1 / u)) * (lo a a (1 / 2) * (u / 2) *
            (2 * (a : ℝ) + 1)) := by ring
        _ ≤ 1 * (lo a a (1 / 2) * (u / 2) * (2 * (a : ℝ) + 1)) := by
            gcongr
        _ = _ := one_mul _
    exact le_of_mul_le_mul_right key hu0
  -- steps from `b = a + 1`
  induction b, (show a + 1 ≤ b by omega) using Nat.le_induction with
  | base => exact hfirst
  | succ b hb ih =>
    have hs := G_step (show a ≤ b by omega)
    rw [lo_succ_right (show a ≤ b by omega)]
    have hb' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hb
    have ih' := ih (by omega) (by omega)
    have hpos : 0 < 2 * (b : ℝ) + 1 := by positivity
    have hc : 0 ≤ (b : ℝ) + 1 - 1 / 2 := by have := b.cast_nonneg (α := ℝ); linarith
    have hk : (a : ℝ) + b + 2 ≤ 2 * b + 1 := by linarith
    have hg0 : 0 ≤ 2 * g (a + b + 1) := by have := g_pos (u := a + b + 1) (by omega); linarith
    refine le_of_mul_le_mul_right ?_ hpos
    calc 2 * g (a + (b + 1) + 1) * (2 * (b : ℝ) + 1)
        ≤ 2 * g (a + b + 1) * ((b : ℝ) + 1 - 1 / 2) * (a + b + 2) := hs
      _ ≤ lo a b (1 / 2) * ((b : ℝ) + 1 - 1 / 2) * (2 * b + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right ih' hc) hk (by positivity)
            (mul_nonneg (hlo0 b) hc)
      _ = _ := by ring

end SmallCircle

end Matveev
