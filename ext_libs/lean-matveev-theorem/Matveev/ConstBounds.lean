module

public import Matveev.Cor23Numerics

/-!
# Bounds for Matveev's constants

Shared by Theorem 2.1 (M6c) and Theorem 2.2 (M6b2):

* the growth of `C(n, χ)`: `4e C(k) ≤ C(k + 1)`, `4e² C(k) ≤ C(k + 1)` (from
  `(1 + 1/x)^{x+1} ≥ e`), `C(n) ≥ 62.5 · 6.25^{n−1}`, `ln C(n) ≥ 10.39 + 3.386 (n − 1)`;
* `C₀(k) ≤ C₀(k + 1)` and the basic properties of `W₀` (`W₀(cB) = ln c + W₀(B)`, monotone,
  `W₀ ≥ 1`);
* small numerical facts (`ln 6.25 ≤ 1.85`, `ln x ≤ x/8 + 1.08`, `(k + 1)! ≤ n^k`).
-/

@[expose] public section

open Real Finset

namespace Matveev

/-- `4e C(k, χ) ≤ C(k + 1, χ)`. -/
lemma four_e_Cn_le (k χ : ℕ) (hχ : 0 < χ) : 4 * exp 1 * Cn k χ ≤ Cn (k + 1) χ := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hfac0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hχ0 : (0 : ℝ) < χ := by exact_mod_cast hχ
  have he : 0 < exp 1 := exp_pos 1
  set P : ℝ := 16 / ((k.factorial : ℝ) * χ) * exp 1 ^ k with hP
  have hP0 : 0 ≤ P := by positivity
  have e1 : Cn (k + 1) χ = P * (4 * exp 1 * ((k + 2) / (k + 1)) * (2 * k + 3 + 2 * χ) *
      (k + 3) * (4 * ((k : ℝ) + 2)) ^ (k + 1) * (exp 1 * (k + 1) / 2) ^ χ) := by
    rw [Cn, hP, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have e2 : 4 * exp 1 * Cn k χ = P * (4 * exp 1 * 1 * (2 * k + 1 + 2 * χ) * (k + 2) *
      (4 * ((k : ℝ) + 1)) ^ (k + 1) * (exp 1 * k / 2) ^ χ) := by
    rw [Cn, hP]; ring
  rw [e1, e2]
  have h1 : (1 : ℝ) ≤ (k + 2) / (k + 1) := by rw [le_div_iff₀ hk1]; linarith
  gcongr <;> linarith

lemma C0_le_succ (k : ℕ) (hk : 1 ≤ k) {D : ℝ} (hD : 1 ≤ D) : C0 k D ≤ C0 (k + 1) D := by
  rw [C0_eq k hk hD, C0_eq (k + 1) (by omega) hD]
  have : log (k : ℝ) ≤ log ((k + 1 : ℕ) : ℝ) :=
    log_le_log (by exact_mod_cast hk) (by exact_mod_cast Nat.le_succ k)
  push_cast at this ⊢
  linarith

lemma W0_inner_pos {B D : ℝ} (hB : 0 < B) (hD : 1 ≤ D) :
    0 < 1.5 * exp 1 * B * D * log (exp 1 * D) := by
  have hL : 1 ≤ log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' (by linarith), log_exp]; have := log_nonneg hD; linarith
  have := exp_pos 1
  have : 0 < D := by linarith
  positivity

lemma W0_mul_left {c B D : ℝ} (hc : 0 < c) (hB : 0 < B) (hD : 1 ≤ D) :
    W0 (c * B) D = log c + W0 B D := by
  rw [W0, W0, ← log_mul hc.ne' (W0_inner_pos hB hD).ne']
  ring_nf

lemma W0_mono {B B' D : ℝ} (hB : 0 < B) (hBB : B ≤ B') (hD : 1 ≤ D) : W0 B D ≤ W0 B' D := by
  rw [W0, W0]
  refine log_le_log (W0_inner_pos hB hD) ?_
  have hL : 0 ≤ log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' (by linarith), log_exp]; have := log_nonneg hD; linarith
  have := exp_pos 1
  have : 0 ≤ D := by linarith
  gcongr

lemma W0_ge_one {B D : ℝ} (hB : 1 ≤ B) (hD : 1 ≤ D) : 1 ≤ W0 B D := by
  rw [W0]
  calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
    _ ≤ _ := log_le_log (exp_pos 1) ?_
  have hL : 1 ≤ log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' (by linarith), log_exp]; have := log_nonneg hD; linarith
  have he := exp_pos 1
  have h1 : exp 1 ≤ 1.5 * exp 1 := by linarith
  have h2 : 1.5 * exp 1 ≤ 1.5 * exp 1 * B := le_mul_of_one_le_right (by positivity) hB
  have h3 : 1.5 * exp 1 * B ≤ 1.5 * exp 1 * B * D :=
    le_mul_of_one_le_right (by positivity) hD
  have h4 : 1.5 * exp 1 * B * D ≤ 1.5 * exp 1 * B * D * log (exp 1 * D) :=
    le_mul_of_one_le_right (by positivity) hL
  linarith

/-- `C(n, χ) ≥ 62.5 · 6.25^{n−1}` for `n ≥ 1`. -/
lemma Cn_ge (m χ : ℕ) (hm : 1 ≤ m) (hχ : χ = 1 ∨ χ = 2) :
    62.5 * 6.25 ^ (m - 1) ≤ Cn m χ := by
  have he := exp_one_gt_d9
  have hχ0 : 0 < χ := by rcases hχ with rfl | rfl <;> norm_num
  induction m, hm using Nat.le_induction with
  | base =>
    rcases hχ with rfl | rfl
    · simp only [Cn]; norm_num; nlinarith
    · simp only [Cn]; norm_num; nlinarith [sq_nonneg (exp 1)]
  | succ k hk ih =>
    have h4 := four_e_Cn_le k χ hχ0
    have h5 : 6.25 * Cn k χ ≤ 4 * exp 1 * Cn k χ :=
      mul_le_mul_of_nonneg_right (by linarith) (Cn_nonneg k χ)
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
    linarith

/-- `e ≤ (1 + 1/(k + 1))^{k+2}`. -/
lemma exp_one_le_pow_succ_div (k : ℕ) : exp 1 ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (k + 2) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hq : 0 < ((k : ℝ) + 2) / ((k : ℝ) + 1) := by positivity
  rw [← exp_log (pow_pos hq _), exp_le_exp, log_pow]
  have h := one_sub_inv_le_log_of_pos hq
  have h2 : 1 - (((k : ℝ) + 2) / ((k : ℝ) + 1))⁻¹ = 1 / ((k : ℝ) + 2) := by
    field_simp; ring
  rw [h2] at h
  push_cast
  calc (1 : ℝ) = ((k : ℝ) + 2) * (1 / ((k : ℝ) + 2)) := by field_simp
    _ ≤ ((k : ℝ) + 2) * log (((k : ℝ) + 2) / ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h hk2.le

/-- `4e² C(k, χ) ≤ C(k + 1, χ)` ([M] §7: `C(n)/C(n−1) > 4e(1 + 1/n)^{n+2}`). -/
lemma four_e_sq_Cn_le (k χ : ℕ) (hχ : 0 < χ) : 4 * exp 1 ^ 2 * Cn k χ ≤ Cn (k + 1) χ := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hfac0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hχ0 : (0 : ℝ) < χ := by exact_mod_cast hχ
  have he : 0 < exp 1 := exp_pos 1
  set q : ℝ := ((k : ℝ) + 2) / ((k : ℝ) + 1) with hq
  have hq1 := exp_one_le_pow_succ_div k
  rw [← hq] at hq1
  set P : ℝ := 16 / ((k.factorial : ℝ) * χ) * exp 1 ^ k with hP
  have hP0 : 0 ≤ P := by positivity
  have e1 : Cn (k + 1) χ = P * (4 * exp 1 * q ^ (k + 2) * (2 * k + 3 + 2 * χ) *
      (k + 3) * (4 * ((k : ℝ) + 1)) ^ (k + 1) * (exp 1 * (k + 1) / 2) ^ χ) := by
    have h4 : (4 * (((k + 1 : ℕ) : ℝ) + 1)) ^ (k + 1 + 1) =
        4 * ((k : ℝ) + 1) * (4 * ((k : ℝ) + 1)) ^ (k + 1) * q ^ (k + 2) := by
      push_cast; rw [hq, div_pow, mul_pow, mul_pow]; field_simp; ring
    rw [Cn, h4, hP, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have e2 : 4 * exp 1 ^ 2 * Cn k χ = P * (4 * exp 1 * exp 1 * (2 * k + 1 + 2 * χ) * (k + 2) *
      (4 * ((k : ℝ) + 1)) ^ (k + 1) * (exp 1 * k / 2) ^ χ) := by
    rw [Cn, hP]; ring
  rw [e1, e2]
  gcongr <;> linarith

lemma four_e_sq_gt : (29.55 : ℝ) < 4 * exp 1 ^ 2 := by
  have := exp_one_gt_d9; nlinarith

/-- `(4e²)^k C(r, χ) ≤ C(r + k, χ)`. -/
lemma Cn_add_ge (r k χ : ℕ) (hχ : 0 < χ) : (4 * exp 1 ^ 2) ^ k * Cn r χ ≤ Cn (r + k) χ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := four_e_sq_Cn_le (r + k) χ hχ
    have h0 : 0 ≤ 4 * exp 1 ^ 2 := by positivity
    calc (4 * exp 1 ^ 2) ^ (k + 1) * Cn r χ = 4 * exp 1 ^ 2 * ((4 * exp 1 ^ 2) ^ k * Cn r χ) := by
          ring
      _ ≤ 4 * exp 1 ^ 2 * Cn (r + k) χ := mul_le_mul_of_nonneg_left ih h0
      _ ≤ Cn (r + k + 1) χ := h

/-- `4.72 · 6.25^k C(r) ≤ C(r + k)` for `k ≥ 1`. -/
lemma Cn_add_ge' (r k χ : ℕ) (hχ : 0 < χ) (hk : 1 ≤ k) :
    4.72 * 6.25 ^ k * Cn r χ ≤ Cn (r + k) χ := by
  refine le_trans ?_ (Cn_add_ge r k χ hχ)
  refine mul_le_mul_of_nonneg_right ?_ (Cn_nonneg r χ)
  have h1 := four_e_sq_gt
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h2 : (6.25 : ℝ) ^ j ≤ (4 * exp 1 ^ 2) ^ j := pow_le_pow_left₀ (by norm_num) (by linarith) j
  rw [pow_succ, pow_succ]
  have : (0 : ℝ) ≤ 6.25 ^ j := by positivity
  nlinarith

lemma Cn_one_ge (χ : ℕ) (hχ : χ = 1 ∨ χ = 2) : 50000 ≤ Cn 1 χ := by
  have he := exp_one_gt_d9
  have h3 : (2.7182818283 : ℝ) ^ 3 ≤ exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he.le 3
  rcases hχ with rfl | rfl
  · simp only [Cn]; norm_num; nlinarith
  · simp only [Cn]; norm_num; nlinarith

/-- `ln C(n, χ) ≥ 10.39 + 3.386 (n − 1)`. -/
lemma log_Cn_ge (n χ : ℕ) (hn : 1 ≤ n) (hχ : χ = 1 ∨ χ = 2) :
    10.39 + 3.386 * ((n : ℝ) - 1) ≤ log (Cn n χ) := by
  have hχ0 : 0 < χ := by rcases hχ with rfl | rfl <;> norm_num
  have h1 := Cn_add_ge 1 (n - 1) χ hχ0
  rw [show 1 + (n - 1) = n by omega] at h1
  have h50 := Cn_one_ge χ hχ
  have he0 : 0 < 4 * exp 1 ^ 2 := by positivity
  have hpos : 0 < (4 * exp 1 ^ 2) ^ (n - 1) * Cn 1 χ := by positivity
  have hl := log_le_log hpos h1
  rw [log_mul (by positivity) (by linarith), log_pow, log_mul (by norm_num) (by positivity),
    log_pow, log_exp] at hl
  have hl50 : 10.39 ≤ log (Cn 1 χ) := by
    have h2 : (2 : ℝ) ^ 15 ≤ Cn 1 χ := by linarith
    have h3 := log_le_log (by positivity) h2
    rw [log_pow] at h3
    have h4 := log_two_gt_d9
    push_cast at h3
    linarith
  have hl4 : 1.386 ≤ log (4 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    have := log_two_gt_d9; push_cast; linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn]; simp
  rw [hcast] at hl
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  push_cast at hl
  have h5 : 3.386 * ((n : ℝ) - 1) ≤ ((n : ℝ) - 1) * (log 4 + 2 * 1) := by nlinarith
  linarith

/-- `(k + 1)! ≤ n^k` for `k + 1 ≤ n`. -/
lemma factorial_succ_le_pow (k n : ℕ) (h : k + 1 ≤ n) : (k + 1).factorial ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ]
    calc (k + 1 + 1) * (k + 1).factorial ≤ n * n ^ k :=
          Nat.mul_le_mul (by omega) (ih (by omega))
      _ = n ^ k * n := by ring

/-- `ln x ≤ x/8 + 1.08`. -/
lemma log_le_eighth (x : ℝ) (hx : 0 < x) : log x ≤ x / 8 + 1.08 := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < x / 8)
  rw [log_div hx.ne' (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow] at h
  have := log_two_lt_d9
  push_cast at h
  linarith

lemma log_six_quarter_le : log (6.25 : ℝ) ≤ 1.85 := by
  have he := exp_one_gt_d9
  have he2 : (7.389 : ℝ) ≤ exp 1 ^ 2 := by nlinarith
  have h := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 6.25 / exp 1 ^ 2)
  rw [log_div (by norm_num) (by positivity), log_pow, log_exp] at h
  have h2 : 6.25 / exp 1 ^ 2 ≤ 0.85 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  push_cast at h
  linarith

end Matveev
