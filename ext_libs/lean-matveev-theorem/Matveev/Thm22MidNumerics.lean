module

public import Matveev.Thm22Indep

/-!
# Numerics of Theorem 2.2 in the mixed case `1 < r < n`

Blueprint M6b2d. After the reduction of [M] §21 (small relations (21.5), Cramer's rule, Theorem 2.1
for the `r` independent logarithms), what remains is the constant inequality `mid_numeric`:

`(C(r) C₀(r) D² Ω_S + 1) W₀(B') ≤ C(n) max{1, n/6} C₀(n) W₀(B) D² Ω`.

This replaces [M]'s Lemma 21.1 and (21.2). The inputs are:

* the Liouville reduction, which makes `B` large: `C(n) max{1, n/6} C₀ W₀ D² Ω ≤ 2n B A_{j₀}`;
* the ratio `C(m + 1) ≥ 4e² C(m)` (`four_e_sq_Cn_le`, from `(1 + 1/x)^{x+1} ≥ e`), so
  `C(n) ≥ 4.72 · 6.25^k C(r)`, which pays for the factor `6.25^k ≥ Ω_S/Ω`;
* the factor `max{1, n/6}`, which pays for `W₀(B') ≈ (r/2) ln(n D³) + 2 ln B`.

The scalar core is `mid_core`.
-/

@[expose] public section

open Real Finset

namespace Matveev

/-- The scalar core of `mid_numeric` (variables stand for logarithms: `La = ln a`, `LD = ln D`,
`ℓℓ = ln ln(eD)`, `Ln = ln n`, `u = ln B`, `w₁ = W₀(1)`, `E` the log of the relation bound). -/
lemma mid_core (n r k ρ w₁ u La LD ℓℓ Ln E : ℝ)
    (hn : n = r + k) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hρ1 : 4.6 ≤ ρ) (hρn : 4.6 * (n / 6) ≤ ρ)
    (hw : 1.33 + LD + ℓℓ ≤ w₁) (hℓℓ0 : 0 ≤ ℓℓ) (hℓℓ : ℓℓ ≤ LD)
    (hu0 : 0 ≤ u) (hu : La + 2 * LD - 1.85 * (n - 1) - 0.7 - Ln ≤ u)
    (hE : E ≤ 1.85 * k + k * Ln + 2.08 + 1.5 * Ln + r / 2 * (Ln + 3 * LD + 2 * ℓℓ) - La - 2 * LD)
    (hLa : 10.39 + 3.386 * (n - 1) ≤ La) (hLn0 : 0 ≤ Ln) (hLn : Ln ≤ n / 8 + 1.08) :
    w₁ + 2 * u + max 0 E + 1 ≤ ρ * (w₁ + u) := by
  have hLD0 : 0 ≤ LD := hℓℓ0.trans hℓℓ
  have hw0 : 0 ≤ w₁ := by linarith
  rcases le_total E 0 with hE0 | hE0
  · rw [max_eq_left hE0]
    have := mul_le_mul_of_nonneg_right hρ1 (add_nonneg hw0 hu0)
    linarith
  rw [max_eq_right hE0]
  -- `ρ ≥ 1 + 0.625 r`
  have hρr : 1 + 0.625 * r ≤ ρ := by linarith
  -- the `ln D` terms
  have hD : 3 * r / 2 * LD + r * ℓℓ ≤ 3 * (ρ - 1) * LD + (ρ - 1) * ℓℓ := by
    rcases le_total r (ρ - 1) with h | h
    · have h1 := mul_le_mul_of_nonneg_right h hℓℓ0
      have h2 : 3 * r / 2 * LD ≤ 3 * (ρ - 1) * LD :=
        mul_le_mul_of_nonneg_right (by linarith) hLD0
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hℓℓ (by linarith : 0 ≤ r - (ρ - 1))
      have h2 : (5 * r / 2 - 4 * (ρ - 1)) * LD ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hLD0
      nlinarith
  -- the products with `ρ`
  have F0 := mul_le_mul_of_nonneg_left hw (by linarith : 0 ≤ ρ - 1)
  have F1 := mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ ρ - 2)
  have F2 := mul_le_mul_of_nonneg_left hLa (by linarith : 0 ≤ ρ - 1)
  have hX : 8.4 + 1.411 * n ≤ 11.02 + 1.536 * (n - 1) - Ln := by linarith
  have F3 : (4.6 * (n / 6) - 2) * (8.4 + 1.411 * n) ≤ (ρ - 2) * (11.02 + 1.536 * (n - 1) - Ln) :=
    mul_le_mul (by linarith) hX (by linarith) (by linarith)
  have F4 : (k + 1.5 + r / 2) * Ln ≤ (n + 0.5) * (n / 8 + 1.08) := by
    have h1 : (k + 1.5 + r / 2) * Ln ≤ (n + 0.5) * Ln :=
      mul_le_mul_of_nonneg_right (by linarith) hLn0
    have h2 := mul_le_mul_of_nonneg_left hLn (by linarith : (0 : ℝ) ≤ n + 0.5)
    linarith
  nlinarith

lemma log_Crel (n r : ℕ) (hn : 1 ≤ n) {D : ℝ} (hD : 1 ≤ D) :
    log (Crel n r D) = log 4 + log n / 2 +
      r / 2 * (log n + 3 * log D + 2 * log (log (exp 1 * D))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD0 : 0 < D := by linarith
  have hL : 1 ≤ log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp]; have := log_nonneg hD; linarith
  have hR : 0 < (n : ℝ) * (D ^ 3 * log (exp 1 * D) ^ 2) := by positivity
  rw [Crel, log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_sqrt hn0.le, log_sqrt (by positivity), log_pow, log_mul hn0.ne' (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow]
  push_cast
  ring

lemma Crel_pos (n r : ℕ) (hn : 1 ≤ n) {D : ℝ} (hD : 1 ≤ D) : 0 < Crel n r D := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD0 : 0 < D := by linarith
  have hL : 1 ≤ log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp]; have := log_nonneg hD; linarith
  unfold Crel
  have : 0 < ((n : ℝ) * (D ^ 3 * log (exp 1 * D) ^ 2)) ^ r := by positivity
  positivity

set_option maxHeartbeats 1000000 in
-- one long assembly of explicit estimates
/-- **The constant inequality of the mixed case** (see the module docstring). `Ω_S` is the
product of the `A_j` over the `r` independent logarithms, `B'` the height parameter of the
reduced form, `μ = A_{j₀}` or `1` (with `lam ≥ ln μ`), `hL` the Liouville reduction. -/
theorem mid_numeric {n r k χ : ℕ} (hχ : χ = 1 ∨ χ = 2) (hn : n = r + k) (hr : 2 ≤ r)
    (hk : 1 ≤ k) {D B A₀ Ω ΩS μ lam B' : ℝ} (hD : 1 ≤ D) (hB : 1 ≤ B) (hA₀ : 0 < A₀)
    (hΩA : A₀ * 0.16 ^ (n - 1) ≤ Ω) (hΩS : 0.16 ^ r ≤ ΩS) (h1 : ΩS ≤ 6.25 ^ k * Ω)
    (hμ : 0 < μ) (hlμ : log μ ≤ lam) (hl0 : 0 ≤ lam) (h2 : ΩS * lam ≤ 6.25 ^ k * Ω)
    (hB' : 1 ≤ B')
    (h3 : B' ≤ max 1 (6.25 ^ k * (k + 1).factorial * Crel n r D * B * (Ω / A₀) * μ))
    (hL : Cn n χ * max 1 ((n : ℝ) / 6) * C0 n D * W0 B D * D ^ 2 * Ω ≤ 2 * n * (B * A₀)) :
    (Cn r χ * C0 r D * D ^ 2 * ΩS + 1) * W0 B' D ≤
      Cn n χ * max 1 ((n : ℝ) / 6) * C0 n D * W0 B D * D ^ 2 * Ω := by
  have hχ0 : 0 < χ := by rcases hχ with rfl | rfl <;> norm_num
  have hn1 : 1 ≤ n := by omega
  have hr1 : 1 ≤ r := by omega
  have hD0 : 0 < D := by linarith
  have hB0 : 0 < B := by linarith
  have hΩ : 0 < Ω := lt_of_lt_of_le (by positivity) hΩA
  have hΩS0 : 0 < ΩS := lt_of_lt_of_le (by positivity) hΩS
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnrk : (n : ℝ) = r + k := by rw [hn]; push_cast; ring
  set M := max 1 ((n : ℝ) / 6) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMn : (n : ℝ) / 6 ≤ M := le_max_right _ _
  -- the constants
  have hCrge := Cn_ge r χ hr1 hχ
  have hCr0 : 0 < Cn r χ := lt_of_lt_of_le (by positivity) hCrge
  have hCn : 4.72 * 6.25 ^ k * Cn r χ ≤ Cn n χ := by
    have := Cn_add_ge' r k χ hχ0 hk; rwa [← hn] at this
  have hCn0 : 0 < Cn n χ := lt_of_lt_of_le (by positivity) hCn
  have hlogD := log_nonneg hD
  have hℓℓ0 : 0 ≤ log (1 + log D) := log_nonneg (by linarith)
  have hC0r : 4.4 * r + 7 ≤ C0 r D := by
    rw [C0_eq r hr1 hD]
    have := log_nonneg (by exact_mod_cast hr1 : (1 : ℝ) ≤ r)
    linarith
  have hC0rn : C0 r D ≤ C0 n D := by
    rw [C0_eq r hr1 hD, C0_eq n hn1 hD]
    have : log (r : ℝ) ≤ log n := log_le_log (by positivity) (by rw [hnrk]; linarith)
    linarith
  have hC0r0 : 0 < C0 r D := by linarith
  set a := Cn n χ * M * C0 n D with ha
  have ha0 : 0 < a := by
    have : 0 < C0 n D := by linarith
    positivity
  -- `(C(r) C₀ D² Ω_S + 1) ≤ 1.01 C(r) C₀ D² Ω_S`
  have hbig : 100 ≤ Cn r χ * C0 r D * D ^ 2 * ΩS := by
    have h6 : (6.25 : ℝ) ^ (r - 1) * 0.16 ^ r = 0.16 := by
      obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    have h10 : 10 ≤ Cn r χ * ΩS := by
      have := mul_le_mul hCrge hΩS (by positivity) hCr0.le
      calc (10 : ℝ) = 62.5 * ((6.25 : ℝ) ^ (r - 1) * 0.16 ^ r) := by rw [h6]; norm_num
        _ = 62.5 * 6.25 ^ (r - 1) * 0.16 ^ r := by ring
        _ ≤ _ := this
    have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
    have h158 : 10 * 15.8 ≤ Cn r χ * ΩS * C0 r D :=
      mul_le_mul h10 (by linarith) (by norm_num) (by positivity)
    have h0 : 0 ≤ Cn r χ * ΩS * C0 r D := by positivity
    calc (100 : ℝ) ≤ Cn r χ * ΩS * C0 r D := by linarith
      _ ≤ Cn r χ * ΩS * C0 r D * D ^ 2 := le_mul_of_one_le_right h0 hD2
      _ = _ := by ring
  -- logarithms
  set w₁ := W0 1 D with hw₁
  set u := log B with hu
  have hu0 : 0 ≤ u := log_nonneg hB
  have hWB : W0 B D = w₁ + u := by
    have := W0_mul_left (c := B) (B := 1) hB0 one_pos hD
    rw [mul_one] at this; rw [this]; ring
  have hWB' : W0 B' D = w₁ + log B' := by
    have := W0_mul_left (c := B') (B := 1) (by linarith) one_pos hD
    rw [mul_one] at this; rw [this]; ring
  have hlD : log (exp 1 * D) = 1 + log D := by
    rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp]
  have hw : 1.33 + log D + log (1 + log D) ≤ w₁ := by
    have hL1 : 0 < 1 + log D := by linarith
    rw [hw₁, W0, mul_one, hlD, log_mul (by positivity) hL1.ne',
      log_mul (by positivity) hD0.ne', log_mul (by norm_num) (exp_pos 1).ne', log_exp]
    have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 1.5)
    norm_num at this
    linarith
  have hℓℓ : log (1 + log D) ≤ log D := by
    have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + log D); linarith
  have hW1 : 1 ≤ W0 B D := W0_ge_one hB hD
  -- the Liouville reduction: `Ω/A₀ ≤ 2nB/(aD²)` and `a D² 0.16^{n−1} ≤ 2nB`
  have hLa : a * D ^ 2 * Ω ≤ 2 * n * (B * A₀) := by
    have h0 : 0 ≤ a * D ^ 2 * Ω := by positivity
    calc a * D ^ 2 * Ω = 1 * (a * D ^ 2 * Ω) := by ring
      _ ≤ W0 B D * (a * D ^ 2 * Ω) := mul_le_mul_of_nonneg_right hW1 h0
      _ = Cn n χ * M * C0 n D * W0 B D * D ^ 2 * Ω := by rw [ha]; ring
      _ ≤ _ := hL
  have hΩA' : Ω / A₀ ≤ 2 * n * B / (a * D ^ 2) := by
    rw [div_le_div_iff₀ hA₀ (by positivity)]
    calc Ω * (a * D ^ 2) = a * D ^ 2 * Ω := by ring
      _ ≤ 2 * n * (B * A₀) := hLa
      _ = 2 * n * B * A₀ := by ring
  have hu₀ : a * D ^ 2 * 0.16 ^ (n - 1) ≤ 2 * n * B := by
    have h0 : 0 ≤ a * D ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hΩA h0
    have h5 : A₀ * (a * D ^ 2 * 0.16 ^ (n - 1)) ≤ A₀ * (2 * n * B) :=
      calc A₀ * (a * D ^ 2 * 0.16 ^ (n - 1)) = a * D ^ 2 * (A₀ * 0.16 ^ (n - 1)) := by ring
        _ ≤ a * D ^ 2 * Ω := this
        _ ≤ 2 * n * (B * A₀) := hLa
        _ = A₀ * (2 * n * B) := by ring
    exact le_of_mul_le_mul_left h5 hA₀
  -- `Z` and `ln B'`
  have hfac : (0 : ℝ) < (k + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hCrel := Crel_pos n r hn1 hD
  set Z := 6.25 ^ k * ((k + 1).factorial : ℝ) * Crel n r D * (2 * n) / (a * D ^ 2) with hZ
  have hZ0 : 0 < Z := by positivity
  have hY : 6.25 ^ k * ((k + 1).factorial : ℝ) * Crel n r D * B * (Ω / A₀) * μ ≤
      B ^ 2 * Z * μ := by
    calc 6.25 ^ k * ((k + 1).factorial : ℝ) * Crel n r D * B * (Ω / A₀) * μ
        ≤ 6.25 ^ k * ((k + 1).factorial : ℝ) * Crel n r D * B * (2 * n * B / (a * D ^ 2)) *
            μ := by gcongr
      _ = B ^ 2 * Z * μ := by rw [hZ]; ring
  have hlogB' : log B' ≤ 2 * u + max 0 (log Z) + lam := by
    have hmax : 0 ≤ max 0 (log Z) := le_max_left _ _
    rcases le_total (6.25 ^ k * ((k + 1).factorial : ℝ) * Crel n r D * B * (Ω / A₀) * μ) 1
      with hY1 | hY1
    · rw [max_eq_left hY1] at h3
      have : B' = 1 := le_antisymm h3 hB'
      rw [this, log_one]; linarith
    · rw [max_eq_right hY1] at h3
      have h4 := log_le_log (by linarith) (h3.trans hY)
      rw [log_mul (by positivity) hμ.ne', log_mul (by positivity) hZ0.ne', log_pow] at h4
      have := le_max_right 0 (log Z)
      push_cast at h4
      linarith
  -- the bound on `ln Z`
  have hfacn : ((k + 1).factorial : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast factorial_succ_le_pow k n (by omega)
  have hlogfac : log ((k + 1).factorial : ℝ) ≤ k * log n := by
    have := log_le_log hfac hfacn; rwa [log_pow] at this
  have h625 := log_six_quarter_le
  have hl2 := log_two_lt_d9
  have hlogZ : log Z ≤ 1.85 * k + k * log n + 2.08 + 1.5 * log n +
      r / 2 * (log n + 3 * log D + 2 * log (1 + log D)) - log a - 2 * log D := by
    have hn0 : (0 : ℝ) < n := by linarith
    rw [hZ, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) hCrel.ne', log_mul (by positivity) hfac.ne', log_pow,
      log_Crel n r hn1 hD, hlD, log_mul (by norm_num) hn0.ne', log_mul ha0.ne' (by positivity),
      log_pow]
    have h4 : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
    rw [h4]
    have : (k : ℝ) * log 6.25 ≤ k * 1.85 := mul_le_mul_of_nonneg_left h625 (by linarith)
    push_cast
    linarith
  -- the bound on `u = ln B`
  have hu₁ : log a + 2 * log D - 1.85 * ((n : ℝ) - 1) - 0.7 - log n ≤ u := by
    have hn0 : (0 : ℝ) < n := by linarith
    have h4 := log_le_log (by positivity) hu₀
    rw [log_mul (by positivity) (by positivity), log_mul ha0.ne' (by positivity), log_pow,
      log_pow, log_mul (by positivity) hB0.ne', log_mul (by norm_num) hn0.ne'] at h4
    have h016 : log (0.16 : ℝ) = - log 6.25 := by
      rw [show (0.16 : ℝ) = (6.25)⁻¹ by norm_num, log_inv]
    rw [h016] at h4
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1]; simp
    rw [hcast] at h4
    have : ((n : ℝ) - 1) * log 6.25 ≤ ((n : ℝ) - 1) * 1.85 :=
      mul_le_mul_of_nonneg_left h625 (by linarith)
    push_cast at h4
    linarith
  have hLa' : 10.39 + 3.386 * ((n : ℝ) - 1) ≤ log a := by
    have h1' := log_Cn_ge n χ hn1 hχ
    rw [ha, log_mul (by positivity) (by linarith), log_mul hCn0.ne' (by linarith)]
    have := log_nonneg hM1
    have : 0 ≤ log (C0 n D) := log_nonneg (by linarith)
    linarith
  -- `ρ`
  set β := Cn r χ * C0 r D * 6.25 ^ k with hβ
  have hβ0 : 0 < β := by positivity
  set ρ := a / (1.01 * β) with hρ
  have haβ : 4.72 * M * β ≤ a := by
    rw [ha, hβ]
    have h1' : 4.72 * 6.25 ^ k * Cn r χ * M ≤ Cn n χ * M :=
      mul_le_mul_of_nonneg_right hCn (by linarith)
    have h2' : 4.72 * 6.25 ^ k * Cn r χ * M * C0 r D ≤ Cn n χ * M * C0 n D :=
      mul_le_mul h1' hC0rn hC0r0.le (by positivity)
    linarith
  have hρM : 4.6 * M ≤ ρ := by
    rw [hρ, le_div_iff₀ (by positivity)]
    have : 0 ≤ M * β := mul_nonneg (by linarith) hβ0.le
    linarith
  have hcore := mid_core n r k ρ w₁ u (log a) (log D) (log (1 + log D)) (log n) (log Z) hnrk hrR
    hkR (by linarith) (by linarith) hw hℓℓ0 hℓℓ hu0 hu₁ hlogZ hLa' (log_nonneg hnR)
    (log_le_eighth n (by linarith))
  -- assembly
  have hWB'0 : 0 ≤ W0 B' D := zero_le_one.trans (W0_ge_one hB' hD)
  have hS : ΩS * W0 B' D ≤ 6.25 ^ k * Ω * (w₁ + 2 * u + max 0 (log Z) + 1) := by
    rw [hWB']
    have hX0 : 0 ≤ w₁ + 2 * u + max 0 (log Z) := by
      have := le_max_left 0 (log Z); linarith
    calc ΩS * (w₁ + log B') ≤ ΩS * (w₁ + 2 * u + max 0 (log Z) + lam) :=
          mul_le_mul_of_nonneg_left (by linarith) hΩS0.le
      _ = ΩS * (w₁ + 2 * u + max 0 (log Z)) + ΩS * lam := by ring
      _ ≤ 6.25 ^ k * Ω * (w₁ + 2 * u + max 0 (log Z)) + 6.25 ^ k * Ω :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hX0) h2
      _ = _ := by ring
  calc (Cn r χ * C0 r D * D ^ 2 * ΩS + 1) * W0 B' D
      ≤ 1.01 * (Cn r χ * C0 r D * D ^ 2 * ΩS) * W0 B' D :=
        mul_le_mul_of_nonneg_right (by linarith) hWB'0
    _ = 1.01 * (Cn r χ * C0 r D * D ^ 2) * (ΩS * W0 B' D) := by ring
    _ ≤ 1.01 * (Cn r χ * C0 r D * D ^ 2) * (6.25 ^ k * Ω * (w₁ + 2 * u + max 0 (log Z) + 1)) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = (1.01 * β) * D ^ 2 * Ω * (w₁ + 2 * u + max 0 (log Z) + 1) := by rw [hβ]; ring
    _ ≤ (1.01 * β) * D ^ 2 * Ω * (ρ * (w₁ + u)) :=
        mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = a * D ^ 2 * Ω * (w₁ + u) := by rw [hρ]; field_simp
    _ = _ := by rw [hWB, ha]; ring

/-- The target is at least `2 (D + 1) ln 2` (used in the Liouville reduction). -/
lemma T_ge {n χ : ℕ} (hχ : χ = 1 ∨ χ = 2) (hn : 1 ≤ n) {D B A₀ Ω : ℝ} (hD : 1 ≤ D)
    (hB : 1 ≤ B) (hA₀ : 0.16 ≤ A₀) (hΩA : A₀ * 0.16 ^ (n - 1) ≤ Ω) :
    2 * (D + 1) * log 2 ≤ Cn n χ * max 1 ((n : ℝ) / 6) * C0 n D * W0 B D * D ^ 2 * Ω := by
  have hC := Cn_ge n χ hn hχ
  have h6 : (6.25 : ℝ) ^ (n - 1) * 0.16 ^ (n - 1) = 1 := by rw [← mul_pow]; norm_num
  have hΩ : 0.16 * 0.16 ^ (n - 1) ≤ Ω :=
    (mul_le_mul_of_nonneg_right hA₀ (by positivity)).trans hΩA
  have hCΩ : 10 ≤ Cn n χ * Ω := by
    have := mul_le_mul hC hΩ (by positivity) (Cn_nonneg n χ)
    calc (10 : ℝ) = 62.5 * 0.16 * ((6.25 : ℝ) ^ (n - 1) * 0.16 ^ (n - 1)) := by rw [h6]; norm_num
      _ = 62.5 * 6.25 ^ (n - 1) * (0.16 * 0.16 ^ (n - 1)) := by ring
      _ ≤ _ := this
  have hC0 : 1 ≤ C0 n D := by
    rw [C0_eq n hn hD]
    have := log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
    have := log_nonneg hD
    have : 0 ≤ log (1 + log D) := log_nonneg (by linarith)
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hW := W0_ge_one hB hD
  have hM : (1 : ℝ) ≤ max 1 ((n : ℝ) / 6) := le_max_left _ _
  have hD2 : D ≤ D ^ 2 := by nlinarith
  have hl2 := log_two_lt_d9
  have h1 : 10 ≤ Cn n χ * Ω * max 1 ((n : ℝ) / 6) * C0 n D * W0 B D :=
    calc (10 : ℝ) ≤ Cn n χ * Ω := hCΩ
      _ ≤ Cn n χ * Ω * max 1 ((n : ℝ) / 6) := le_mul_of_one_le_right (by linarith) hM
      _ ≤ Cn n χ * Ω * max 1 ((n : ℝ) / 6) * C0 n D := le_mul_of_one_le_right (by positivity) hC0
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hW
  have h2 : 10 * D ≤ Cn n χ * Ω * max 1 ((n : ℝ) / 6) * C0 n D * W0 B D * D ^ 2 :=
    mul_le_mul h1 hD2 (by linarith) (by positivity)
  have : 2 * (D + 1) * log 2 ≤ 10 * D := by nlinarith
  calc 2 * (D + 1) * log 2 ≤ 10 * D := this
    _ ≤ _ := h2
    _ = _ := by ring

lemma Crel_mono {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) {D : ℝ} (hD : 1 ≤ D) :
    Crel (n - 1) (r - 1) D ≤ Crel n r D := by
  have hD0 : 0 < D := by linarith
  have hL : 1 ≤ log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp]; have := log_nonneg hD; linarith
  have hR : 1 ≤ D ^ 3 * log (exp 1 * D) ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD)
    (one_le_pow₀ hL)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnR : 1 ≤ (n : ℝ) * (D ^ 3 * log (exp 1 * D) ^ 2) := by nlinarith
  have hle : ((n : ℝ) - 1) * (D ^ 3 * log (exp 1 * D) ^ 2) ≤
      (n : ℝ) * (D ^ 3 * log (exp 1 * D) ^ 2) := by nlinarith
  unfold Crel
  rw [hcast]
  have h1 : √((n : ℝ) - 1) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by linarith)
  have h2 : (((n : ℝ) - 1) * (D ^ 3 * log (exp 1 * D) ^ 2)) ^ (r - 1) ≤
      ((n : ℝ) * (D ^ 3 * log (exp 1 * D) ^ 2)) ^ r := by
    calc (((n : ℝ) - 1) * (D ^ 3 * log (exp 1 * D) ^ 2)) ^ (r - 1)
        ≤ ((n : ℝ) * (D ^ 3 * log (exp 1 * D) ^ 2)) ^ (r - 1) :=
          pow_le_pow_left₀ (by nlinarith) hle _
      _ ≤ _ := pow_le_pow_right₀ hnR (by omega)
  gcongr

end Matveev
