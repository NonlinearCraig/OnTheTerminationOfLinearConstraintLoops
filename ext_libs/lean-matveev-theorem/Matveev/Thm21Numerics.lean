module

public import Matveev.ConstBounds

/-!
# Numerics of the reductions of Theorem 2.1 ([M] §§6–7)

Blueprint M6c1.

* `xi0_le`: `ξ₀(ν) ≤ 2 · 6.2^ν`; `Cn_ge_pow`: `C(n) ≥ 50000 · 29.55^{n−1}`.
* `Cn_add_ge_mul`: `C(r + j) ≥ (4e²)^j (r + j)/r · C(r)`. This is sharper than `Cn_add_ge`; the
  factor `(r + j)/r` comes from `((k+1)/k)^χ` in the ratio `C(k+1)/C(k)`.
* `T21_ge`: the target `C(n) C₀ W₀ D² Ω` is at least `100(D + 1) ln 2`, given (5.2).
* `n_one_numeric` (Lemma 6.3) and `lemma71_numeric` (the constants of Lemma 7.1).
-/

@[expose] public section

open Real Finset

namespace Matveev

lemma sq_le_two_mul_two_pow (ν : ℕ) : ν ^ 2 ≤ 2 * 2 ^ ν := by
  induction ν with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.lt_or_ge k 3 with h | h
    · interval_cases k <;> norm_num
    · have : 2 * k + 1 ≤ k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        _ ≤ 2 * 2 ^ k + 2 * 2 ^ k := by omega
        _ = 2 * 2 ^ (k + 1) := by ring

lemma xi0_pos (ν χ : ℕ) (hχ : χ = 1 ∨ χ = 2) : 0 < xi0 ν χ := by
  unfold xi0
  have : (0 : ℝ) < χ := by rcases hχ with rfl | rfl <;> norm_num
  split_ifs <;> positivity

lemma xi0_le (ν χ : ℕ) (hχ : χ = 1 ∨ χ = 2) : xi0 ν χ ≤ 2 * 6.2 ^ ν := by
  unfold xi0
  split_ifs with h0 h1
  · subst h0; norm_num
  · subst h1; norm_num
  · have hν : (1 : ℝ) ≤ ν := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have hsq : (ν : ℝ) ^ 2 ≤ 2 * 2 ^ ν := by exact_mod_cast sq_le_two_mul_two_pow ν
    have hp : (ν : ℝ) ^ χ / χ ≤ (ν : ℝ) ^ 2 := by
      rcases hχ with rfl | rfl <;> norm_num <;> nlinarith
    have h31 : (0 : ℝ) ≤ 3.1 ^ ν := by positivity
    calc 3.1 ^ ν * (ν : ℝ) ^ χ / χ = 3.1 ^ ν * ((ν : ℝ) ^ χ / χ) := by ring
      _ ≤ 3.1 ^ ν * (2 * 2 ^ ν) := mul_le_mul_of_nonneg_left (hp.trans hsq) h31
      _ = 2 * 6.2 ^ ν := by rw [show (6.2 : ℝ) = 3.1 * 2 by norm_num, mul_pow]; ring

lemma Cn_ge_pow (n χ : ℕ) (hn : 1 ≤ n) (hχ : χ = 1 ∨ χ = 2) :
    50000 * 29.55 ^ (n - 1) ≤ Cn n χ := by
  have hχ0 : 0 < χ := by rcases hχ with rfl | rfl <;> norm_num
  have h1 := Cn_add_ge 1 (n - 1) χ hχ0
  rw [show 1 + (n - 1) = n by omega] at h1
  have h2 : (29.55 : ℝ) ^ (n - 1) ≤ (4 * exp 1 ^ 2) ^ (n - 1) :=
    pow_le_pow_left₀ (by norm_num) four_e_sq_gt.le _
  have h3 := Cn_one_ge χ hχ
  calc 50000 * 29.55 ^ (n - 1) ≤ Cn 1 χ * (4 * exp 1 ^ 2) ^ (n - 1) :=
        mul_le_mul h3 h2 (by positivity) (by linarith)
    _ = (4 * exp 1 ^ 2) ^ (n - 1) * Cn 1 χ := by ring
    _ ≤ _ := h1

/-- `4e² (k + 1)/k · C(k, χ) ≤ C(k + 1, χ)` for `k ≥ 1`. -/
lemma four_e_sq_mul_Cn_le (k χ : ℕ) (hk : 1 ≤ k) (hχ : 0 < χ) :
    4 * exp 1 ^ 2 * (((k : ℝ) + 1) / k) * Cn k χ ≤ Cn (k + 1) χ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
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
  have e2 : 4 * exp 1 ^ 2 * (((k : ℝ) + 1) / k) * Cn k χ = P * (4 * exp 1 * exp 1 *
      (2 * k + 1 + 2 * χ) * (k + 2) * (4 * ((k : ℝ) + 1)) ^ (k + 1) *
      ((exp 1 * k / 2) ^ χ * (((k : ℝ) + 1) / k))) := by
    rw [Cn, hP]; ring
  have hpow : (exp 1 * k / 2) ^ χ * (((k : ℝ) + 1) / k) ≤ (exp 1 * (k + 1) / 2) ^ χ := by
    have hsplit : exp 1 * ((k : ℝ) + 1) / 2 = exp 1 * k / 2 * (((k : ℝ) + 1) / k) := by
      field_simp
    have hq' : (1 : ℝ) ≤ ((k : ℝ) + 1) / k := by rw [le_div_iff₀ hk0]; linarith
    rw [hsplit, mul_pow]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hq' hχ.ne') (by positivity)
  rw [e1, e2]
  gcongr
  all_goals linarith

/-- `(4e²)^j (r + j)/r · C(r, χ) ≤ C(r + j, χ)` for `r ≥ 1`. -/
lemma Cn_add_ge_mul (r j χ : ℕ) (hr : 1 ≤ r) (hχ : 0 < χ) :
    (4 * exp 1 ^ 2) ^ j * (((r + j : ℕ) : ℝ) / r) * Cn r χ ≤ Cn (r + j) χ := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  induction j with
  | zero => simp [hr0.ne']
  | succ j ih =>
    have h := four_e_sq_mul_Cn_le (r + j) χ (by omega) hχ
    have hrj : (0 : ℝ) < ((r + j : ℕ) : ℝ) := by exact_mod_cast (show 0 < r + j by omega)
    have h0 : 0 ≤ 4 * exp 1 ^ 2 * ((((r + j : ℕ) : ℝ) + 1) / ((r + j : ℕ) : ℝ)) := by positivity
    calc (4 * exp 1 ^ 2) ^ (j + 1) * (((r + (j + 1) : ℕ) : ℝ) / r) * Cn r χ
        = 4 * exp 1 ^ 2 * ((((r + j : ℕ) : ℝ) + 1) / ((r + j : ℕ) : ℝ)) *
            ((4 * exp 1 ^ 2) ^ j * (((r + j : ℕ) : ℝ) / r) * Cn r χ) := by
          push_cast; field_simp; ring
      _ ≤ 4 * exp 1 ^ 2 * ((((r + j : ℕ) : ℝ) + 1) / ((r + j : ℕ) : ℝ)) * Cn (r + j) χ :=
          mul_le_mul_of_nonneg_left ih h0
      _ ≤ Cn (r + j + 1) χ := h
      _ = _ := by rw [add_assoc]

/-- `ln(e^{4+ν} D) ≤ C₀(n, D)` for `ν ≤ n`. -/
lemma log_le_C0 {n : ℕ} (hn : 1 ≤ n) {ν : ℝ} (hν : ν ≤ n) {D : ℝ} (hD : 1 ≤ D) :
    log (exp (4 + ν) * D) ≤ C0 n D := by
  have hD0 : 0 < D := by linarith
  rw [log_mul (exp_pos _).ne' hD0.ne', log_exp, C0_eq n hn hD]
  have := log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have := log_nonneg hD
  have : 0 ≤ log (1 + log D) := log_nonneg (by linarith)
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- From (5.2): `C₀ D Ω > 1/ξ₀(n)`. -/
lemma C0_mul_gt {n χ : ℕ} (hn : 1 ≤ n) (hχ : χ = 1 ∨ χ = 2) {D Ω : ℝ} (hD : 1 ≤ D)
    (hΩ : 0 ≤ Ω)
    (h51 : 1 < Ω * xi0 n χ * D * log (exp (4 + n) * D)) :
    1 < C0 n D * D * Ω * xi0 n χ := by
  have hl := log_le_C0 hn (le_refl (n : ℝ)) hD
  have hx := xi0_pos n χ hχ
  have hD0 : 0 ≤ D := by linarith
  have h0 : 0 ≤ Ω * xi0 n χ * D := by positivity
  calc 1 < Ω * xi0 n χ * D * log (exp (4 + n) * D) := h51
    _ ≤ Ω * xi0 n χ * D * C0 n D := mul_le_mul_of_nonneg_left hl h0
    _ = _ := by ring

/-- The target is at least `2(D + 1) ln 2` (for the Liouville reduction), given (5.2). -/
lemma T21_ge {n χ : ℕ} (hn : 1 ≤ n) (hχ : χ = 1 ∨ χ = 2) {D B Ω : ℝ} (hD : 1 ≤ D)
    (hB : 1 ≤ B) (hΩ : 0 ≤ Ω) (h51 : 1 < Ω * xi0 n χ * D * log (exp (4 + n) * D)) :
    100 * (D + 1) * log 2 ≤ Cn n χ * C0 n D * W0 B D * D ^ 2 * Ω := by
  have h1 := C0_mul_gt hn hχ hD hΩ h51
  have hx := xi0_le n χ hχ
  have hx0 := xi0_pos n χ hχ
  have hC := Cn_ge_pow n χ hn hχ
  have hW := W0_ge_one hB hD
  have h62 : (6.2 : ℝ) ^ n = 6.2 * 6.2 ^ (n - 1) := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  have h29 : (6.2 : ℝ) ^ (n - 1) ≤ 29.55 ^ (n - 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hCx : 280 * xi0 n χ ≤ Cn n χ := by nlinarith
  have hl2 := log_two_lt_d9
  have hC0 : 0 ≤ C0 n D * D * Ω := by
    have := xi0_pos n χ hχ; nlinarith
  -- `C(n) C₀ D Ω ≥ 280`
  have h2 : 280 ≤ Cn n χ * (C0 n D * D * Ω) := by
    calc (280 : ℝ) = 280 * 1 := by ring
      _ ≤ 280 * (C0 n D * D * Ω * xi0 n χ) := by nlinarith
      _ = 280 * xi0 n χ * (C0 n D * D * Ω) := by ring
      _ ≤ Cn n χ * (C0 n D * D * Ω) := mul_le_mul_of_nonneg_right hCx hC0
  have h3 : Cn n χ * (C0 n D * D * Ω) * D ≤ Cn n χ * C0 n D * W0 B D * D ^ 2 * Ω := by
    have : 0 ≤ Cn n χ * (C0 n D * D * Ω) * D := by
      have := Cn_nonneg n χ; have : (0 : ℝ) ≤ D := by linarith
      positivity
    calc Cn n χ * (C0 n D * D * Ω) * D = 1 * (Cn n χ * (C0 n D * D * Ω) * D) := by ring
      _ ≤ W0 B D * (Cn n χ * (C0 n D * D * Ω) * D) := mul_le_mul_of_nonneg_right hW this
      _ = _ := by ring
  nlinarith

/-- **Lemma 6.3** (`n = 1`), the constants: Liouville's bound `(D + 1) ln 2 + A₁` is below the
target, given (5.2) for `ν = 1`. -/
lemma n_one_numeric {χ : ℕ} (hχ : χ = 1 ∨ χ = 2) {D B A₀ : ℝ} (hD : 1 ≤ D) (hB : 1 ≤ B)
    (h51 : 1 < A₀ * xi0 1 χ * D * log (exp (4 + ((1 : ℕ) : ℝ)) * D)) :
    (D + 1) * log 2 + A₀ < Cn 1 χ * C0 1 D * W0 B D * D ^ 2 * A₀ := by
  have hD0 : 0 < D := by linarith
  have hlog : 0 < log (exp (4 + ((1 : ℕ) : ℝ)) * D) := by
    rw [log_mul (exp_pos _).ne' hD0.ne', log_exp]; have := log_nonneg hD; push_cast; linarith
  have hx1 : xi0 1 χ = 1.5 := by simp [xi0]
  have hA₀ : 0 < A₀ := by
    by_contra h
    push Not at h
    have : A₀ * xi0 1 χ * D * log (exp (4 + ((1 : ℕ) : ℝ)) * D) ≤ 0 := by
      rw [hx1]
      have : A₀ * 1.5 * D ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg this hlog.le
    linarith
  have h1 := C0_mul_gt le_rfl hχ hD hA₀.le h51
  rw [hx1] at h1
  have hC := Cn_one_ge χ hχ
  have hW := W0_ge_one hB hD
  have hC01 : 1 ≤ C0 1 D := by
    rw [C0_eq 1 le_rfl hD]
    have := log_nonneg hD
    have : 0 ≤ log (1 + log D) := log_nonneg (by linarith)
    norm_num
    linarith
  have hl2 := log_two_lt_d9
  -- `T ≥ 50000 C₀ D A₀ · D` and `T ≥ 50000 A₀`
  have hX : 0 ≤ C0 1 D * D * A₀ := by positivity
  have hT1 : 50000 * (C0 1 D * D * A₀) * D ≤ Cn 1 χ * C0 1 D * W0 B D * D ^ 2 * A₀ := by
    have h0 : 0 ≤ C0 1 D * D * A₀ * D := by positivity
    calc 50000 * (C0 1 D * D * A₀) * D = 50000 * 1 * (C0 1 D * D * A₀ * D) := by ring
      _ ≤ Cn 1 χ * W0 B D * (C0 1 D * D * A₀ * D) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hC hW (by norm_num) (by linarith)) h0
      _ = _ := by ring
  have hT2 : 50000 * A₀ ≤ Cn 1 χ * C0 1 D * W0 B D * D ^ 2 * A₀ := by
    have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
    have h0 : (1 : ℝ) ≤ C0 1 D * W0 B D * D ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC01 hW) hD2
    calc 50000 * A₀ = 50000 * 1 * A₀ := by ring
      _ ≤ Cn 1 χ * (C0 1 D * W0 B D * D ^ 2) * A₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hC h0 (by norm_num) (by linarith)) hA₀.le
      _ = _ := by ring
  have h3 : 50000 / 1.5 * D ≤ 50000 * (C0 1 D * D * A₀) * D := by
    have : 1 / 1.5 ≤ C0 1 D * D * A₀ := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    nlinarith
  nlinarith

set_option maxHeartbeats 400000 in
-- one assembly of explicit estimates
/-- **Lemma 7.1**, the constants. The reduced form `c₀ Λ = Σ c_i ln β_i` in `r < n` logarithms has
height parameter `B' ≤ max{1, r B P/(A₀ Ω_J)} ≤ B²` and `|c₀| ≤ B`, where `P = ∏ ‖Z_i‖_A`,
`Ω_J` is the product of `A_j` over `r − 1` independent logarithms (bounded below by (5.2)), and
`hL` is the Liouville reduction. Then Theorem 2.1 for `r` gives the bound for `n`. -/
lemma lemma71_numeric {n r k χ : ℕ} (hχ : χ = 1 ∨ χ = 2) (hn : n = r + k) (hr : 1 ≤ r)
    (hk : 1 ≤ k) {D B A₀ Ω ΩJ P c₀ B' : ℝ} (hD : 1 ≤ D) (hB : 1 ≤ B) (hA₀ : 0 < A₀)
    (hΩJ : 0 < ΩJ) (hP0 : 0 ≤ P) (hΩ : 0 ≤ Ω)
    (h1 : P ≤ 1 / 2 * (4 * exp 1 ^ 2) ^ k * Ω)
    (h2 : 1 < ΩJ * xi0 (r - 1) χ * D * log (exp (4 + ((r - 1 : ℕ) : ℝ)) * D))
    (h3 : 1 < Ω * xi0 n χ * D * log (exp (4 + n) * D))
    (h4 : Cn n χ * C0 n D * W0 B D * D ^ 2 * Ω ≤ 2 * n * (B * A₀))
    (hc₀ : 1 ≤ c₀) (h5 : c₀ * (A₀ * ΩJ) ≤ P)
    (hB'1 : 1 ≤ B') (hB' : B' ≤ max 1 (r * B * P / (A₀ * ΩJ))) :
    Cn r χ * C0 r D * W0 B' D * D ^ 2 * P + log c₀ ≤ Cn n χ * C0 n D * W0 B D * D ^ 2 * Ω := by
  have hχ0 : 0 < χ := by rcases hχ with rfl | rfl <;> norm_num
  have hn1 : 1 ≤ n := by omega
  have hD0 : 0 < D := by linarith
  have hB0 : 0 < B := by linarith
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (n : ℝ) = r + k := by rw [hn]; push_cast; ring
  set C₀ := C0 n D with hC₀
  set W := W0 B D with hWdef
  have hW := W0_ge_one hB hD
  have hC00 : 0 < C₀ := by
    have h := log_le_C0 hn1 (ν := 0) (by positivity) hD
    rw [log_mul (exp_pos _).ne' hD0.ne', log_exp] at h
    have := log_nonneg hD
    linarith
  set ξ' := xi0 (r - 1) χ with hξ'
  have hξ'0 := xi0_pos (r - 1) χ hχ
  -- `Ω_J ξ' D C₀ > 1`
  have hJ : 1 < ΩJ * ξ' * D * C₀ := by
    have hl := log_le_C0 hn1 (ν := ((r - 1 : ℕ) : ℝ))
      (by have : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 1
          linarith) hD
    have h0 : 0 ≤ ΩJ * ξ' * D := by positivity
    calc 1 < _ := h2
      _ ≤ ΩJ * ξ' * D * C₀ := mul_le_mul_of_nonneg_left hl h0
  -- the growth of `C(n)`
  have hCnr : (4 * exp 1 ^ 2) ^ k * ((n : ℝ) / r) * Cn r χ ≤ Cn n χ := by
    have := Cn_add_ge_mul r k χ hr hχ0
    rw [← hn] at this; exact this
  have hCr_big : (r : ℝ) ^ 2 * ξ' ≤ Cn r χ := by
    have hsq : ((r : ℝ)) ^ 2 ≤ 2 * 2 ^ r := by exact_mod_cast sq_le_two_mul_two_pow r
    have hx := xi0_le (r - 1) χ hχ
    have hC := Cn_ge_pow r χ hr hχ
    have h2r : (2 : ℝ) ^ r = 2 * 2 ^ (r - 1) := by
      rw [← pow_succ', show r - 1 + 1 = r by omega]
    have h12 : (2 : ℝ) ^ (r - 1) * 6.2 ^ (r - 1) ≤ 29.55 ^ (r - 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h0 : (0 : ℝ) ≤ (r : ℝ) ^ 2 := by positivity
    calc (r : ℝ) ^ 2 * ξ' ≤ (2 * 2 ^ r) * (2 * 6.2 ^ (r - 1)) :=
          mul_le_mul hsq hx hξ'0.le (by positivity)
      _ = 8 * (2 ^ (r - 1) * 6.2 ^ (r - 1)) := by rw [h2r]; ring
      _ ≤ 8 * 29.55 ^ (r - 1) := by linarith
      _ ≤ 50000 * 29.55 ^ (r - 1) := by
          have : (0 : ℝ) ≤ 29.55 ^ (r - 1) := by positivity
          linarith
      _ ≤ _ := hC
  have hE0 : 0 ≤ (4 * exp 1 ^ 2) ^ k := by positivity
  have hkey : r * n * (4 * exp 1 ^ 2) ^ k * ξ' ≤ Cn n χ := by
    have hr0 : (0 : ℝ) < r := by linarith
    calc r * n * (4 * exp 1 ^ 2) ^ k * ξ' = (4 * exp 1 ^ 2) ^ k * ((n : ℝ) / r) * (r ^ 2 * ξ') := by
          field_simp
      _ ≤ (4 * exp 1 ^ 2) ^ k * ((n : ℝ) / r) * Cn r χ :=
          mul_le_mul_of_nonneg_left hCr_big (by positivity)
      _ ≤ _ := hCnr
  -- `r B P ≤ B² A₀ Ω_J`
  set G := Cn n χ * C₀ * W * D ^ 2 with hG
  have hCn0 : 0 < Cn n χ := lt_of_lt_of_le (by positivity) (Cn_ge_pow n χ hn1 hχ)
  have hG0 : 0 < G := by positivity
  have e1 : r * B * P * G ≤ r * n * B ^ 2 * A₀ * (4 * exp 1 ^ 2) ^ k := by
    have h4' : G * Ω ≤ 2 * n * (B * A₀) := by rw [hG]; linarith
    calc r * B * P * G ≤ r * B * (1 / 2 * (4 * exp 1 ^ 2) ^ k * Ω) * G :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hG0.le
      _ = r * B * (1 / 2) * (4 * exp 1 ^ 2) ^ k * (G * Ω) := by ring
      _ ≤ r * B * (1 / 2) * (4 * exp 1 ^ 2) ^ k * (2 * n * (B * A₀)) :=
          mul_le_mul_of_nonneg_left h4' (by positivity)
      _ = r * n * B ^ 2 * A₀ * (4 * exp 1 ^ 2) ^ k := by ring
  have e2 : r * n * B ^ 2 * A₀ * (4 * exp 1 ^ 2) ^ k * ξ' ≤ B ^ 2 * A₀ * Cn n χ := by
    calc r * n * B ^ 2 * A₀ * (4 * exp 1 ^ 2) ^ k * ξ' =
          B ^ 2 * A₀ * (r * n * (4 * exp 1 ^ 2) ^ k * ξ') := by ring
      _ ≤ B ^ 2 * A₀ * Cn n χ := mul_le_mul_of_nonneg_left hkey (by positivity)
  have e3 : B ^ 2 * A₀ * Cn n χ ≤ B ^ 2 * A₀ * ΩJ * G * ξ' := by
    have hWD : 1 ≤ W * D := one_le_mul_of_one_le_of_one_le hW hD
    have h0 : 0 ≤ B ^ 2 * A₀ * Cn n χ := by positivity
    calc B ^ 2 * A₀ * Cn n χ = B ^ 2 * A₀ * Cn n χ * (1 * 1) := by ring
      _ ≤ B ^ 2 * A₀ * Cn n χ * ((W * D) * (ΩJ * ξ' * D * C₀)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hWD hJ.le (by norm_num) (by linarith)) h0
      _ = _ := by rw [hG]; ring
  have hrBP : r * B * P ≤ B ^ 2 * (A₀ * ΩJ) := by
    have h6 : r * B * P * (G * ξ') ≤ B ^ 2 * (A₀ * ΩJ) * (G * ξ') := by
      have := mul_le_mul_of_nonneg_right e1 hξ'0.le
      calc r * B * P * (G * ξ') = r * B * P * G * ξ' := by ring
        _ ≤ r * n * B ^ 2 * A₀ * (4 * exp 1 ^ 2) ^ k * ξ' := this
        _ ≤ B ^ 2 * A₀ * Cn n χ := e2
        _ ≤ B ^ 2 * A₀ * ΩJ * G * ξ' := e3
        _ = B ^ 2 * (A₀ * ΩJ) * (G * ξ') := by ring
    exact le_of_mul_le_mul_right h6 (by positivity)
  -- `B' ≤ B²`, `W₀(B') ≤ 2 W₀(B)`, `c₀ ≤ B`
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have hB'B : B' ≤ B ^ 2 := by
    refine hB'.trans (max_le hB2 ?_)
    rw [div_le_iff₀ (by positivity)]; exact hrBP
  have hlogB : log B ≤ W := by
    have h := W0_mul_left (c := B) (B := 1) hB0 one_pos hD
    rw [mul_one] at h
    have := W0_ge_one (le_refl 1) hD
    rw [hWdef, h]; linarith
  have hW' : W0 B' D ≤ 2 * W := by
    have h1' := W0_mono (by linarith) hB'B hD
    rw [sq, W0_mul_left hB0 hB0 hD] at h1'
    linarith
  have hc₀B : c₀ ≤ B := by
    have h6 : c₀ * r * B * (A₀ * ΩJ) ≤ B ^ 2 * (A₀ * ΩJ) := by
      calc c₀ * r * B * (A₀ * ΩJ) = r * B * (c₀ * (A₀ * ΩJ)) := by ring
        _ ≤ r * B * P := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ ≤ _ := hrBP
    have h7 : c₀ * r * B ≤ B ^ 2 := le_of_mul_le_mul_right h6 (by positivity)
    have h8 : c₀ * B ≤ c₀ * r * B := by
      have : c₀ * B * 1 ≤ c₀ * B * r := mul_le_mul_of_nonneg_left hrR (by positivity)
      linarith
    have h9 : c₀ * B ≤ B * B := by rw [← sq]; linarith
    exact le_of_mul_le_mul_right h9 hB0
  have hlogc : log c₀ ≤ W := (log_le_log (by linarith) hc₀B).trans hlogB
  -- the main term
  have hC0r : C0 r D ≤ C₀ := by
    rw [hC₀, C0_eq r hr hD, C0_eq n hn1 hD]
    have : log (r : ℝ) ≤ log n := log_le_log (by linarith) (by rw [hnR]; linarith)
    linarith
  have hC0r0 : 0 ≤ C0 r D := (C0_nonneg r hr hD)
  have hCr0 : 0 ≤ Cn r χ := Cn_nonneg r χ
  have hW'0 : 0 ≤ W0 B' D := zero_le_one.trans (W0_ge_one hB'1 hD)
  have hmain : Cn r χ * C0 r D * W0 B' D * D ^ 2 * P ≤
      (4 * exp 1 ^ 2) ^ k * Cn r χ * C₀ * W * D ^ 2 * Ω := by
    have hA : Cn r χ * C0 r D * W0 B' D ≤ Cn r χ * C₀ * (2 * W) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hC0r hCr0) hW' hW'0
        (mul_nonneg hCr0 hC00.le)
    calc Cn r χ * C0 r D * W0 B' D * D ^ 2 * P
        = (Cn r χ * C0 r D * W0 B' D) * (D ^ 2 * P) := by ring
      _ ≤ (Cn r χ * C₀ * (2 * W)) * (D ^ 2 * (1 / 2 * (4 * exp 1 ^ 2) ^ k * Ω)) :=
          mul_le_mul hA (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
            (by positivity)
      _ = _ := by ring
  -- the final comparison, multiplied by `n`
  set X := Cn n χ * C₀ * W * D ^ 2 * Ω with hX
  have hnW : (n : ℝ) * W ≤ X := by
    have h1' := C0_mul_gt hn1 hχ hD hΩ h3
    have hCn_big : (n : ℝ) * xi0 n χ ≤ Cn n χ := by
      have hn2 : ((n : ℝ)) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
      have hx := xi0_le n χ hχ
      have hC := Cn_ge_pow n χ hn1 hχ
      have h12 : (2 : ℝ) ^ n * 6.2 ^ n = 12.4 * (2 ^ (n - 1) * 6.2 ^ (n - 1)) := by
        rw [← mul_pow, ← mul_pow, show (2 : ℝ) * 6.2 = 12.4 by norm_num, ← pow_succ',
          show n - 1 + 1 = n by omega]
      have h29 : (2 : ℝ) ^ (n - 1) * 6.2 ^ (n - 1) ≤ 29.55 ^ (n - 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have hx0 := xi0_pos n χ hχ
      calc (n : ℝ) * xi0 n χ ≤ 2 ^ n * (2 * 6.2 ^ n) := mul_le_mul hn2 hx hx0.le (by positivity)
        _ = 2 * (2 ^ n * 6.2 ^ n) := by ring
        _ ≤ 2 * (12.4 * 29.55 ^ (n - 1)) := by rw [h12]; linarith
        _ ≤ 50000 * 29.55 ^ (n - 1) := by
            have : (0 : ℝ) ≤ 29.55 ^ (n - 1) := by positivity
            linarith
        _ ≤ _ := hC
    -- `Cn(n) C₀ D Ω ≥ n`
    have h2' : (n : ℝ) ≤ Cn n χ * (C₀ * D * Ω) := by
      have h0 : 0 ≤ C₀ * D * Ω := by positivity
      calc (n : ℝ) = n * 1 := by ring
        _ ≤ n * (C₀ * D * Ω * xi0 n χ) := mul_le_mul_of_nonneg_left h1'.le (by positivity)
        _ = (n * xi0 n χ) * (C₀ * D * Ω) := by ring
        _ ≤ Cn n χ * (C₀ * D * Ω) := mul_le_mul_of_nonneg_right hCn_big h0
    have h3' : Cn n χ * (C₀ * D * Ω) ≤ Cn n χ * C₀ * D ^ 2 * Ω := by
      have h0 : 0 ≤ Cn n χ * (C₀ * D * Ω) := by positivity
      calc Cn n χ * (C₀ * D * Ω) = Cn n χ * (C₀ * D * Ω) * 1 := by ring
        _ ≤ Cn n χ * (C₀ * D * Ω) * D := mul_le_mul_of_nonneg_left hD h0
        _ = _ := by ring
    calc (n : ℝ) * W ≤ (Cn n χ * C₀ * D ^ 2 * Ω) * W :=
          mul_le_mul_of_nonneg_right (h2'.trans h3') (by linarith)
      _ = X := by rw [hX]; ring
  have hnmain : (n : ℝ) * ((4 * exp 1 ^ 2) ^ k * Cn r χ) ≤ r * Cn n χ := by
    have hr0 : (0 : ℝ) < r := by linarith
    have := mul_le_mul_of_nonneg_left hCnr hr0.le
    calc (n : ℝ) * ((4 * exp 1 ^ 2) ^ k * Cn r χ) =
          r * ((4 * exp 1 ^ 2) ^ k * ((n : ℝ) / r) * Cn r χ) := by field_simp
      _ ≤ _ := this
  have hX0 : 0 ≤ X := by positivity
  have hfin : (n : ℝ) * ((4 * exp 1 ^ 2) ^ k * Cn r χ * C₀ * W * D ^ 2 * Ω + W) ≤ n * X := by
    have hY0 : 0 ≤ C₀ * W * D ^ 2 * Ω := by positivity
    have h6 : (n : ℝ) * ((4 * exp 1 ^ 2) ^ k * Cn r χ) * (C₀ * W * D ^ 2 * Ω) ≤
        r * Cn n χ * (C₀ * W * D ^ 2 * Ω) := mul_le_mul_of_nonneg_right hnmain hY0
    have h7 : X ≤ (k : ℝ) * X := le_mul_of_one_le_left hX0 hkR
    calc (n : ℝ) * ((4 * exp 1 ^ 2) ^ k * Cn r χ * C₀ * W * D ^ 2 * Ω + W)
        = (n : ℝ) * ((4 * exp 1 ^ 2) ^ k * Cn r χ) * (C₀ * W * D ^ 2 * Ω) + n * W := by ring
      _ ≤ r * Cn n χ * (C₀ * W * D ^ 2 * Ω) + X := add_le_add h6 hnW
      _ ≤ r * X + k * X := by
          have : r * Cn n χ * (C₀ * W * D ^ 2 * Ω) = r * X := by rw [hX]; ring
          linarith
      _ = n * X := by rw [hnR]; ring
  have hfin' : (4 * exp 1 ^ 2) ^ k * Cn r χ * C₀ * W * D ^ 2 * Ω + W ≤ X :=
    le_of_mul_le_mul_left hfin (by linarith)
  linarith

end Matveev
