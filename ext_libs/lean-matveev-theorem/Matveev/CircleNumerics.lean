module

public import Matveev.Lemma151
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# The polynomial part on the big circle ([M] Lemma 15.1 at `|z| = R_{s,ν}`)

Blueprint M6c4e, item 4 ("the numerical crux"). On the circle `|ζ| = R_{s,ν}` the polynomial
part of `Ψ_s` is bounded through Lemma 8.2 with `Q = e(1 + 2^{S−s}(R_{s,ν} + 1)/H)`, and we need
`Q ≤ e^{C₀(N)}`. The `D`, `N` dependence cancels, and what is left is an inequality in `n, κ`.
It is tight in the exponent of `n`: `4e³ ≤ e^{4.4}`, i.e. `ln 4 + 3 ≤ 4.4`. So `ξ` is bounded
sharply, by Stirling (`xiP_stirling`), not by `xiP_le`.

* `xiP_stirling`: `ξ√(2πn) ≤ 8(n + 2.1)2^{n+1}e^{n+1}(n + 1)(½nη)^κ`;
* `eta_comb`: `(½nη)^κ η ≤ ½n e^{2n+3.06}` for `κ ∈ {1, 2}`;
* `circle_core`: `e(1 + e^{−3}n²ξη2^{n−1}·8.4(n + 1)/0.85) ≤ e^{4.4n+7}n^{5.5}`.
-/

@[expose] public section

open Real Finset

namespace Matveev

/-- `(1 + 1/n)^n ≤ e`. -/
lemma one_add_inv_pow_le_exp (n : ℕ) : (1 + 1 / (n : ℝ)) ^ n ≤ exp 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := add_one_le_exp (1 / (n : ℝ))
  calc (1 + 1 / (n : ℝ)) ^ n ≤ exp (1 / n) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith) n
    _ = exp 1 := by rw [← exp_natCast_mul]; congr 1; field_simp

/-- **Stirling for `ξ`**: `ξ√(2πn) ≤ 8(n + 2.1)2^{n+1}e^{n+1}(n + 1)(½nη)^κ`. -/
lemma xiP_stirling (n κ : ℕ) :
    xiP n κ * √(2 * π * n) ≤
      8 * ((n : ℝ) + 2.1) * ((n : ℝ) / 2 * etaP n κ) ^ κ *
        (2 ^ (n + 1) * ((n : ℝ) + 1) * exp ((n : ℝ) + 1)) := by
  have hS := Stirling.le_factorial_stirling n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  -- `(n + 1)^n ≤ e nⁿ`
  have h1 : ((n : ℝ) + 1) ^ n ≤ exp 1 * (n : ℝ) ^ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : ((n : ℝ) + 1) ^ n = (1 + 1 / (n : ℝ)) ^ n * (n : ℝ) ^ n := by
      rw [← mul_pow]; congr 1; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (one_add_inv_pow_le_exp n) (by positivity)
  -- `√(2πn)(n + 1)^n ≤ n! e^{n+1}`
  have h2 : √(2 * π * n) * ((n : ℝ) + 1) ^ n ≤ n.factorial * exp ((n : ℝ) + 1) := by
    have e1 : exp ((n : ℝ) + 1) = exp 1 * exp 1 ^ n := by
      rw [← exp_natCast_mul, ← exp_add]; ring_nf
    have e2 : ((n : ℝ) / exp 1) ^ n * exp 1 ^ n = (n : ℝ) ^ n := by
      rw [← mul_pow, div_mul_cancel₀ _ (exp_pos 1).ne']
    calc √(2 * π * n) * ((n : ℝ) + 1) ^ n ≤ √(2 * π * n) * (exp 1 * (n : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left h1 (sqrt_nonneg _)
      _ = (√(2 * π * n) * ((n : ℝ) / exp 1) ^ n) * (exp 1 * exp 1 ^ n) := by rw [← e2]; ring
      _ ≤ n.factorial * (exp 1 * exp 1 ^ n) := mul_le_mul_of_nonneg_right hS (by positivity)
      _ = n.factorial * exp ((n : ℝ) + 1) := by rw [e1]
  set Y := ((n : ℝ) / 2 * etaP n κ) ^ κ with hY
  have hY0 : 0 ≤ Y := by rw [hY]; unfold etaP; positivity
  have e : xiP n κ * √(2 * π * n) =
      (8 * ((n : ℝ) + 2.1) * Y) * (2 ^ (n + 1) * ((n : ℝ) + 1) *
        (√(2 * π * n) * ((n : ℝ) + 1) ^ n)) / n.factorial := by
    unfold xiP; rw [← hY, mul_pow, pow_succ ((n : ℝ) + 1)]; ring
  rw [e, div_le_iff₀ hf]
  have h8 : 0 ≤ 8 * ((n : ℝ) + 2.1) * Y := by positivity
  calc (8 * ((n : ℝ) + 2.1) * Y) * (2 ^ (n + 1) * ((n : ℝ) + 1) *
        (√(2 * π * n) * ((n : ℝ) + 1) ^ n))
      ≤ (8 * ((n : ℝ) + 2.1) * Y) * (2 ^ (n + 1) * ((n : ℝ) + 1) *
        (n.factorial * exp ((n : ℝ) + 1))) := by gcongr
    _ = 8 * ((n : ℝ) + 2.1) * Y * (2 ^ (n + 1) * ((n : ℝ) + 1) * exp ((n : ℝ) + 1)) *
        n.factorial := by ring

/-- `(½nη)^κ η ≤ ½n e^{2n+3.06}` for `κ ∈ {1, 2}`. -/
lemma eta_comb (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    ((n : ℝ) / 2 * etaP n κ) ^ κ * etaP n κ ≤ (n : ℝ) / 2 * exp (2 * n + 3.06) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rcases hκ with rfl | rfl
  · unfold etaP
    rw [pow_one, mul_assoc, ← exp_add]
    apply le_of_eq; congr 2; push_cast; ring
  · unfold etaP
    have h := add_one_le_exp ((n : ℝ) / 2 - 1)
    have e : ((n : ℝ) / 2 * exp (1 + ((n : ℝ) + 0.53) / ((2 : ℕ) : ℝ))) ^ 2 *
        exp (1 + ((n : ℝ) + 0.53) / ((2 : ℕ) : ℝ)) =
        (n : ℝ) / 2 * ((n : ℝ) / 2 * exp (1.5 * n + 3.795)) := by
      rw [mul_pow, ← exp_natCast_mul, mul_assoc, ← exp_add]; push_cast; ring_nf
    rw [e]
    have hn2 : 0 ≤ (n : ℝ) / 2 := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hn2
    calc (n : ℝ) / 2 * exp (1.5 * n + 3.795) ≤ exp ((n : ℝ) / 2 - 1) * exp (1.5 * n + 3.795) :=
          mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
      _ = exp (2 * n + 2.795) := by rw [← exp_add]; ring_nf
      _ ≤ exp (2 * n + 3.06) := exp_le_exp.mpr (by linarith)

/-- `4 ≤ e^{1.4}`. -/
lemma four_le_exp : (4 : ℝ) ≤ exp 1.4 := by
  have h1 := exp_one_gt_d9
  have h2 := Real.sum_le_exp_of_nonneg (x := (0.4 : ℝ)) (by norm_num) 4
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h2
  norm_num at h2
  rw [show (1.4 : ℝ) = 1 + 0.4 by norm_num, exp_add]
  nlinarith [exp_pos (0.4 : ℝ)]

/-- `e^{1.06} ≤ 2.892`. -/
lemma exp_106_le : exp 1.06 ≤ 2.892 := by
  have h1 := exp_one_lt_d9
  have h2 := exp_bound_div_one_sub_of_interval (x := (0.06 : ℝ)) (by norm_num) (by norm_num)
  rw [show (1.06 : ℝ) = 1 + 0.06 by norm_num, exp_add]
  have h3 : exp 0.06 ≤ 1.0639 := by
    refine h2.trans ?_; norm_num
  nlinarith [exp_pos (1 : ℝ), exp_pos (0.06 : ℝ)]

/-- **The `n, κ` core of the circle bound**:
`e(1 + e^{−3}n²ξη2^{n−1}·8.4(n + 1)/0.85) ≤ e^{4.4n+7}n^{5.5}`. -/
theorem circle_core (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    exp 1 * (1 + exp (-3) * (n : ℝ) ^ 2 * xiP n κ * etaP n κ * 2 ^ (n - 1) *
      (8.4 * ((n : ℝ) + 1)) / 0.85) ≤ exp (4.4 * n + 7) * (n : ℝ) ^ (5.5 : ℝ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hxi := xiP_stirling n κ
  have heta := eta_comb n κ hn hκ
  have hη0 : 0 < etaP n κ := by unfold etaP; positivity
  have hξ0 : 0 < xiP n κ := xiP_pos n κ (by omega)
  set K := exp (-3) * (n : ℝ) ^ 2 * xiP n κ * etaP n κ * 2 ^ (n - 1) *
      (8.4 * ((n : ℝ) + 1)) / 0.85 with hK
  set A := exp (4.4 * n) * (n : ℝ) ^ (5.5 : ℝ) with hA
  -- `√(2πn) = √(2π)√n` and `n^{5.5} = n⁵√n`
  have hsq : √(2 * π * n) = √(2 * π) * √n := sqrt_mul (by positivity) _
  have h55 : (n : ℝ) ^ (5.5 : ℝ) = (n : ℝ) ^ 5 * √n := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_add hn0]; norm_num
  have hsn : 0 < √(n : ℝ) := sqrt_pos.mpr hn0
  -- `2^{n+1}2^{n−1} = 4ⁿ`, and `4ⁿ e^{3n} ≤ e^{4.4n}`
  have h4 : (2 : ℝ) ^ (n + 1) * 2 ^ (n - 1) = 4 ^ n := by
    rw [← pow_add, show n + 1 + (n - 1) = 2 * n by omega, pow_mul]; norm_num
  have h4e : (4 : ℝ) ^ n * exp (3 * n) ≤ exp (4.4 * n) := by
    have : (4 : ℝ) ^ n ≤ exp 1.4 ^ n := pow_le_pow_left₀ (by norm_num) four_le_exp n
    calc (4 : ℝ) ^ n * exp (3 * n) ≤ exp 1.4 ^ n * exp (3 * n) :=
          mul_le_mul_of_nonneg_right this (exp_pos _).le
      _ = exp (4.4 * n) := by rw [← exp_natCast_mul, ← exp_add]; ring_nf
  -- the polynomial factor
  have hpoly : ((n : ℝ) + 2.1) * ((n : ℝ) + 1) ^ 2 ≤ 4.62 * (n : ℝ) ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hn'),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hn')) (sub_nonneg.mpr hn')]
  -- `K√(2πn) ≤ 39.53 e^{1.06} 4ⁿe^{3n} n³(n + 2.1)(n + 1)²`
  have hK1 : K * √(2 * π * n) ≤ 67.2 / 1.7 * exp 1.06 * ((4 : ℝ) ^ n * exp (3 * n)) *
      ((n : ℝ) ^ 3 * (((n : ℝ) + 2.1) * ((n : ℝ) + 1) ^ 2)) := by
    have hX : xiP n κ * √(2 * π * n) * etaP n κ ≤
        8 * ((n : ℝ) + 2.1) * ((n : ℝ) / 2 * exp (2 * n + 3.06)) *
          (2 ^ (n + 1) * ((n : ℝ) + 1) * exp ((n : ℝ) + 1)) := by
      calc xiP n κ * √(2 * π * n) * etaP n κ
          ≤ 8 * ((n : ℝ) + 2.1) * ((n : ℝ) / 2 * etaP n κ) ^ κ *
              (2 ^ (n + 1) * ((n : ℝ) + 1) * exp ((n : ℝ) + 1)) * etaP n κ :=
            mul_le_mul_of_nonneg_right hxi hη0.le
        _ = 8 * ((n : ℝ) + 2.1) * (((n : ℝ) / 2 * etaP n κ) ^ κ * etaP n κ) *
              (2 ^ (n + 1) * ((n : ℝ) + 1) * exp ((n : ℝ) + 1)) := by ring
        _ ≤ _ := by gcongr
    have hc : 0 ≤ exp (-3) * (n : ℝ) ^ 2 * 2 ^ (n - 1) * (8.4 * ((n : ℝ) + 1)) / 0.85 := by
      positivity
    have e1 : K * √(2 * π * n) = (exp (-3) * (n : ℝ) ^ 2 * 2 ^ (n - 1) *
        (8.4 * ((n : ℝ) + 1)) / 0.85) * (xiP n κ * √(2 * π * n) * etaP n κ) := by
      rw [hK]; ring
    have e2 : exp (-3) * exp (2 * n + 3.06) * exp ((n : ℝ) + 1) = exp 1.06 * exp (3 * n) := by
      rw [← exp_add, ← exp_add, ← exp_add]; ring_nf
    rw [e1]
    calc (exp (-3) * (n : ℝ) ^ 2 * 2 ^ (n - 1) * (8.4 * ((n : ℝ) + 1)) / 0.85) *
          (xiP n κ * √(2 * π * n) * etaP n κ)
        ≤ (exp (-3) * (n : ℝ) ^ 2 * 2 ^ (n - 1) * (8.4 * ((n : ℝ) + 1)) / 0.85) *
          (8 * ((n : ℝ) + 2.1) * ((n : ℝ) / 2 * exp (2 * n + 3.06)) *
            (2 ^ (n + 1) * ((n : ℝ) + 1) * exp ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hX hc
      _ = 67.2 / 1.7 * (exp (-3) * exp (2 * n + 3.06) * exp ((n : ℝ) + 1)) *
          ((2 : ℝ) ^ (n + 1) * 2 ^ (n - 1)) *
          ((n : ℝ) ^ 3 * (((n : ℝ) + 2.1) * ((n : ℝ) + 1) ^ 2)) := by ring
      _ = _ := by rw [e2, h4]; ring
  -- so `K ≤ 215 A`
  have hpi : 2.5065 ≤ √(2 * π) := by
    have := pi_gt_d4
    rw [show (2.5065 : ℝ) = √(2.5065 ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact sqrt_le_sqrt (by nlinarith)
  have he := exp_106_le
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hK2 : K ≤ 215 * A := by
    have hpos : 0 < √(2 * π) * √n := by positivity
    have hn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
    have h4e0 : 0 ≤ (4 : ℝ) ^ n * exp (3 * n) := by positivity
    have hstep : K * (√(2 * π) * √n) ≤ 67.2 / 1.7 * 2.892 * exp (4.4 * n) *
        ((n : ℝ) ^ 3 * (4.62 * (n : ℝ) ^ 3)) := by
      rw [← hsq]
      refine hK1.trans ?_
      gcongr
    have hR : 67.2 / 1.7 * 2.892 * exp (4.4 * n) * ((n : ℝ) ^ 3 * (4.62 * (n : ℝ) ^ 3)) ≤
        215 * A * (√(2 * π) * √n) := by
      have hsn2 : √(n : ℝ) * √n = n := mul_self_sqrt hn0.le
      have e : (n : ℝ) ^ 3 * (n : ℝ) ^ 3 = (n : ℝ) ^ 5 * √n * √n := by
        rw [mul_assoc, hsn2]; ring
      rw [hA, h55]
      have hE : 0 ≤ exp (4.4 * n) * ((n : ℝ) ^ 5 * √n * √n) := by positivity
      calc 67.2 / 1.7 * 2.892 * exp (4.4 * n) * ((n : ℝ) ^ 3 * (4.62 * (n : ℝ) ^ 3))
          = 67.2 / 1.7 * 2.892 * 4.62 * (exp (4.4 * n) * ((n : ℝ) ^ 5 * √n * √n)) := by
            rw [← e]; ring
        _ ≤ 215 * 2.5065 * (exp (4.4 * n) * ((n : ℝ) ^ 5 * √n * √n)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hE
        _ ≤ 215 * √(2 * π) * (exp (4.4 * n) * ((n : ℝ) ^ 5 * √n * √n)) := by gcongr
        _ = 215 * (exp (4.4 * n) * ((n : ℝ) ^ 5 * √n)) * (√(2 * π) * √n) := by ring
    exact le_of_mul_le_mul_right (hstep.trans hR) hpos
  -- `1 ≤ A`
  have hA1 : 1 ≤ A := by
    rw [hA]
    have h1 : 1 ≤ exp (4.4 * (n : ℝ)) := one_le_exp (by positivity)
    have h2 : 1 ≤ (n : ℝ) ^ (5.5 : ℝ) := one_le_rpow (by linarith) (by norm_num)
    nlinarith
  have he7 : exp 1 * 216 ≤ exp 7 := by
    have h6 : (216 : ℝ) ≤ exp 6 := by
      have := add_one_le_exp (6 : ℝ)
      have h3 := Real.sum_le_exp_of_nonneg (x := (6 : ℝ)) (by norm_num) 7
      simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h3
      norm_num at h3
      linarith
    calc exp 1 * 216 ≤ exp 1 * exp 6 := by gcongr
      _ = exp 7 := by rw [← exp_add]; norm_num
  have e7 : exp (4.4 * n + 7) * (n : ℝ) ^ (5.5 : ℝ) = exp 7 * A := by
    rw [hA, exp_add]; ring
  rw [e7]
  calc exp 1 * (1 + K) ≤ exp 1 * (216 * A) := by gcongr; linarith
    _ = (exp 1 * 216) * A := by ring
    _ ≤ exp 7 * A := by gcongr

namespace MData

variable {P : MData}

set_option maxHeartbeats 1000000 in -- a long chain of real estimates
/-- **The polynomial part on the big circle** ([M] Lemma 15.1 for `|z| = R_{s,ν}`):
`e(1 + 2^{S−s}(R_{s,ν} + 1)/H) ≤ e^{C₀(N)}` for `s ≤ S`, `ν + 1 ≤ n`. -/
theorem Valid.poly_circle_le (hP : P.Valid) {s ν : ℕ} (hs : s ≤ P.S) (hν : ν + 1 ≤ P.n) :
    exp 1 * (1 + 2 ^ (P.S - s) * (P.R s ν + 1) / P.H) ≤ exp P.C0N := by
  have hn := hP.n_ge
  have hD := hP.hD
  have hN := hP.N_ge
  have hlD := hP.logeD
  have hc1 := hP.c1_pos
  have hW := hP.W0N_ge
  have hH := hP.H_ge
  have he0 := eps0_le P.n P.κ hP.hn hP.hκ
  have hL1 : 1 ≤ P.L := by
    unfold L; rw [le_div_iff₀ hc1]; linarith [hP.c1_le_mu]
  have hL0 : 0 < P.L := by linarith
  have hTL : (P.T s : ℝ) ≤ P.L := by
    refine (hP.T_le s).trans ?_
    unfold L
    have h2 : ((2 : ℝ) ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hm : 0 ≤ P.mu / P.c1 := div_nonneg hP.mu_pos.le hc1.le
    calc ((2 : ℝ) ^ s)⁻¹ * P.mu / P.c1 = ((2 : ℝ) ^ s)⁻¹ * (P.mu / P.c1) := by ring
      _ ≤ 1 * (P.mu / P.c1) := mul_le_mul_of_nonneg_right h2 hm
      _ = P.mu / P.c1 := one_mul _
  have hcard := (hP.eq115 s ν).2
  have hG : P.G = P.W0N * P.c1 * P.L := by
    unfold G L mu; field_simp
  have h2ν : (2 : ℝ) ^ ν ≤ 2 ^ (P.n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2n : (1 : ℝ) ≤ 2 ^ (P.n - 1) := one_le_pow₀ (by norm_num)
  have hη1 : 1 ≤ P.eta := by unfold eta etaP; exact one_le_exp (by positivity)
  have hT0 : (0 : ℝ) ≤ P.T s := Nat.cast_nonneg _
  set c : ℝ := (2 : ℝ) ^ (P.S - s) with hcdef
  have hc : c * 2 ^ s = 2 ^ P.S := by rw [hcdef, ← pow_add, Nat.sub_add_cancel hs]
  have hcS : c ≤ 2 ^ P.S := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hS0 : (0 : ℝ) < 2 ^ P.S := by positivity
  -- `|𝒳|(T + 1)/L ≤ 2^{n−1}(4Dc₁W₀ + 6)`
  set E : ℝ := 2 ^ (P.n - 1) * (4 * P.D * P.c1 * P.W0N + 6) with hE
  have hXL : (P.Xset s ν).card * ((P.T s : ℝ) + 1) ≤ E * P.L := by
    have hG0 : 0 ≤ 4 * P.D * P.G + 3 * P.T s + 3 := by
      have := hP.G_pos; positivity
    calc (P.Xset s ν).card * ((P.T s : ℝ) + 1) ≤ 2 ^ ν * (4 * P.D * P.G + 3 * P.T s + 3) := hcard
      _ ≤ 2 ^ (P.n - 1) * (4 * P.D * P.G + 3 * P.T s + 3) :=
          mul_le_mul_of_nonneg_right h2ν hG0
      _ ≤ 2 ^ (P.n - 1) * ((4 * P.D * P.c1 * P.W0N + 6) * P.L) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hG]; nlinarith
      _ = E * P.L := by rw [hE]; ring
  -- `c(R + 1) ≤ 2^S η 2^{n−1}(4Dc₁W₀ + 7)`
  have hcR : c * (P.R s ν + 1) ≤ 2 ^ P.S * P.eta * (2 ^ (P.n - 1) * (4 * P.D * P.c1 * P.W0N + 7)) := by
    have e : c * P.R s ν = 2 ^ P.S * P.eta *
        ((P.Xset s ν).card * ((P.T s : ℝ) + 1) / P.L) := by
      unfold R; rw [← hc]; field_simp
    have h1 : (P.Xset s ν).card * ((P.T s : ℝ) + 1) / P.L ≤ E := by
      rw [div_le_iff₀ hL0]; exact hXL
    have hSη : 0 ≤ 2 ^ P.S * P.eta := by positivity
    have hE1 : E + 1 ≤ 2 ^ (P.n - 1) * (4 * P.D * P.c1 * P.W0N + 7) := by
      rw [hE]; nlinarith
    calc c * (P.R s ν + 1) = c * P.R s ν + c := by ring
      _ ≤ 2 ^ P.S * P.eta * E + 2 ^ P.S * P.eta := by
          rw [e]
          have : c ≤ 2 ^ P.S * P.eta := hcS.trans (le_mul_of_one_le_right hS0.le hη1)
          have := mul_le_mul_of_nonneg_left h1 hSη
          linarith
      _ = 2 ^ P.S * P.eta * (E + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hE1 hSη
  -- divide by `H ≥ 0.85W₀`, and `(4Dc₁W₀ + 7)/W₀ ≤ D·8.4(n + 1)`
  have hW0 : 0 < P.W0N := by linarith
  have hH0 : (0 : ℝ) < P.H := by linarith
  have hc1n : 4 * P.c1 + 0.38 ≤ 8.4 * ((P.n : ℝ) + 1) := by
    unfold c1 e0; nlinarith
  have hfrac : (4 * P.D * P.c1 * P.W0N + 7) / (0.85 * P.W0N) ≤
      P.D * (8.4 * ((P.n : ℝ) + 1)) / 0.85 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h7 : 7 ≤ 0.38 * P.W0N := by linarith
    have : 4 * P.D * P.c1 * P.W0N + 7 ≤ P.D * (4 * P.c1 + 0.38) * P.W0N := by nlinarith
    have h2 : P.D * (4 * P.c1 + 0.38) ≤ P.D * (8.4 * ((P.n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hc1n (by linarith)
    nlinarith
  set K : ℝ := exp (-3) * (P.n : ℝ) ^ 2 * xiP P.n P.κ * etaP P.n P.κ * 2 ^ (P.n - 1) *
      (8.4 * ((P.n : ℝ) + 1)) / 0.85 with hK
  set Mf : ℝ := P.N * P.D ^ 2 * log (exp 1 * P.D) with hMf
  have hMf1 : 1 ≤ Mf := by
    rw [hMf]
    have : 1 ≤ (P.N : ℝ) * P.D ^ 2 := one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hD)
    exact one_le_mul_of_one_le_of_one_le this hlD
  have hkey : c * (P.R s ν + 1) / P.H ≤ K * Mf := by
    have hS2 := two_pow_S_lt hP
    have hA : 0 ≤ P.eta * 2 ^ (P.n - 1) := by positivity
    calc c * (P.R s ν + 1) / P.H
        ≤ 2 ^ P.S * P.eta * (2 ^ (P.n - 1) * (4 * P.D * P.c1 * P.W0N + 7)) / (0.85 * P.W0N) :=
          div_le_div₀ (by positivity) hcR (by positivity) hH
      _ = 2 ^ P.S * (P.eta * 2 ^ (P.n - 1)) *
          ((4 * P.D * P.c1 * P.W0N + 7) / (0.85 * P.W0N)) := by ring
      _ ≤ 2 * P.Sarg * (P.eta * 2 ^ (P.n - 1)) * (P.D * (8.4 * ((P.n : ℝ) + 1)) / 0.85) := by
          have hSa : 0 < P.Sarg := lt_of_lt_of_le one_pos hP.Sarg_ge
          have hfr : 0 ≤ (4 * P.D * P.c1 * P.W0N + 7) / (0.85 * P.W0N) := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_right hS2.le hA) hfrac hfr (by positivity)
      _ = K * Mf := by
          rw [hK, hMf]; unfold Sarg xi eta; ring
  have hK0 : 0 ≤ K := by
    rw [hK]; have := xiP_pos P.n P.κ (by have := hP.hn; omega); unfold etaP; positivity
  have hcore := circle_core P.n P.κ hP.hn hP.hκ
  rw [← hK] at hcore
  have hC : exp P.C0N = exp (4.4 * P.n + 7) * (P.n : ℝ) ^ (5.5 : ℝ) * Mf := by
    unfold C0N
    rw [exp_log (by have := hP.n_ge; positivity), hMf]; ring
  rw [hC]
  calc exp 1 * (1 + c * (P.R s ν + 1) / P.H) ≤ exp 1 * (1 + K * Mf) := by gcongr
    _ ≤ exp 1 * ((1 + K) * Mf) := by gcongr; nlinarith
    _ = exp 1 * (1 + K) * Mf := by ring
    _ ≤ exp (4.4 * P.n + 7) * (P.n : ℝ) ^ (5.5 : ℝ) * Mf := by gcongr

end MData

end Matveev
