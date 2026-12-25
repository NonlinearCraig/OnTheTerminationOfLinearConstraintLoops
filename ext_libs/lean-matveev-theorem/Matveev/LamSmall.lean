module

public import Matveev.Nodes

/-!
# `LamSmall` from the assumption (12.2)

Blueprint M6c4f, item 2. [M] (12.2) is `ln|Λ| < −2^{n+1}((2n+1)/κ + 2 + 1/η + nε₁)ξDωC₀W₀`, and
`ξDωC₀W₀ = DG`. We use the weaker `ln|Λ| < −2^{n+1}((2n+1)/κ + 2)DG` and derive `LamSmall a s ν`
for `s ≤ S`, `ν + 1 ≤ n` (`Hyp.lamSmall_of_log`). With `B = 2^{n+1}DG` and
`N = |𝒳_{s,ν}|(T_s + 1) ≤ 1.02B`, the exponent of `LamSmall` is
`≤ 1.02B(q + 2.08) + O(L + D + C₀ + ln N)`, `q = (n + 0.53)/κ`, against
`((2n+1)/κ + 2)B`: the margin is `≥ 1.08B`.
-/

@[expose] public section

open Real Finset

namespace Matveev

namespace MData

variable {P : MData}

/-- `2·Sarg ≤ e^{C₀}` (from `circle_core`). -/
lemma Valid.two_Sarg_le (hP : P.Valid) : 2 * P.Sarg ≤ exp P.C0N := by
  have hcore := circle_core P.n P.κ hP.hn hP.hκ
  have hn := hP.n_ge
  have hD := hP.hD
  have hN := hP.N_ge
  have hlD := hP.logeD
  have hξ := hP.xi_pos
  have hη : 1 ≤ P.eta := by unfold eta etaP; exact one_le_exp (by positivity)
  set K := exp (-3) * (P.n : ℝ) ^ 2 * xiP P.n P.κ * etaP P.n P.κ * 2 ^ (P.n - 1) *
    (8.4 * ((P.n : ℝ) + 1)) / 0.85 with hK
  have hK1 : exp (-3) * (P.n : ℝ) ^ 2 * P.xi ≤ K := by
    have h2 : (1 : ℝ) ≤ 2 ^ (P.n - 1) := one_le_pow₀ (by norm_num)
    have hfac : 1 ≤ etaP P.n P.κ * 2 ^ (P.n - 1) * (8.4 * ((P.n : ℝ) + 1)) / 0.85 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (1 : ℝ) ≤ etaP P.n P.κ * 2 ^ (P.n - 1) := one_le_mul_of_one_le_of_one_le hη h2
      nlinarith
    have h0 : 0 ≤ exp (-3) * (P.n : ℝ) ^ 2 * P.xi := by positivity
    calc exp (-3) * (P.n : ℝ) ^ 2 * P.xi ≤ exp (-3) * (P.n : ℝ) ^ 2 * P.xi *
          (etaP P.n P.κ * 2 ^ (P.n - 1) * (8.4 * ((P.n : ℝ) + 1)) / 0.85) :=
          le_mul_of_one_le_right h0 hfac
      _ = K := by rw [hK]; unfold xi; ring
  have hK0 : 0 ≤ K := le_trans (by positivity) hK1
  have hKe : K ≤ exp (4.4 * P.n + 7) * (P.n : ℝ) ^ (5.5 : ℝ) := by
    have he := add_one_le_exp (1 : ℝ)
    nlinarith
  have hC : exp P.C0N = exp (4.4 * P.n + 7) * (P.n : ℝ) ^ (5.5 : ℝ) *
      (P.N * P.D ^ 2 * log (exp 1 * P.D)) := by
    unfold C0N
    rw [exp_log (by positivity)]; ring
  have hS : 2 * P.Sarg = exp (-3) * (P.n : ℝ) ^ 2 * P.xi * (P.N * P.D * log (exp 1 * P.D)) := by
    unfold Sarg; ring
  rw [hS, hC]
  have hM : P.N * P.D * log (exp 1 * P.D) ≤ P.N * P.D ^ 2 * log (exp 1 * P.D) := by
    have : P.D ≤ P.D ^ 2 := by nlinarith
    have h0 : (0 : ℝ) ≤ P.N := by positivity
    have h1 : (0 : ℝ) ≤ log (exp 1 * P.D) := by linarith
    calc P.N * P.D * log (exp 1 * P.D) = P.N * log (exp 1 * P.D) * P.D := by ring
      _ ≤ P.N * log (exp 1 * P.D) * P.D ^ 2 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = P.N * P.D ^ 2 * log (exp 1 * P.D) := by ring
  have h0 : 0 ≤ P.N * P.D * log (exp 1 * P.D) := by
    have : (0 : ℝ) ≤ P.N := by positivity
    have : (0 : ℝ) ≤ log (exp 1 * P.D) := by linarith
    positivity
  calc exp (-3) * (P.n : ℝ) ^ 2 * P.xi * (P.N * P.D * log (exp 1 * P.D))
      ≤ (exp (4.4 * P.n + 7) * (P.n : ℝ) ^ (5.5 : ℝ)) * (P.N * P.D * log (exp 1 * P.D)) :=
        mul_le_mul_of_nonneg_right (hK1.trans hKe) h0
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (by positivity)

/-- `10⁴ C₀ ≤ G`. -/
lemma Valid.C0N_le_G (hP : P.Valid) : 10000 * P.C0N ≤ P.G := by
  have h1 := hP.one_le_e1_W0N
  have h3 : P.e1 ≤ 0.0001 := eps1_le_1e4 _ _ hP.hn hP.hκ
  have hC := hP.C0N_pos
  have hx : 0 < P.xi * P.om * P.W0N := by
    have := hP.xi_pos; have := hP.om_pos; have := hP.W0N_pos; positivity
  have h4 : 10000 ≤ P.xi * P.om * P.W0N := by
    have : P.e1 * P.xi * P.om * P.W0N ≤ 0.0001 * (P.xi * P.om * P.W0N) := by
      have := mul_le_mul_of_nonneg_right h3 hx.le
      linarith
    linarith
  have e : P.G = P.C0N * (P.xi * P.om * P.W0N) := by unfold G; ring
  rw [e]
  nlinarith

/-- `111L ≤ G` (`G = c₁W₀L`, `c₁ ≥ 6`, `W₀ ≥ 18.5`). -/
lemma Valid.L_le_G (hP : P.Valid) : 111 * P.L ≤ P.G := by
  have hc0 := hP.c1_pos
  have hG : P.G = P.W0N * P.c1 * P.L := by unfold G L mu; field_simp
  have hc1 : 6 ≤ P.c1 := by
    have := hP.e0_pos; have := hP.n_ge; unfold c1; nlinarith
  have hW := hP.W0N_ge
  have hL := hP.L_nonneg
  rw [hG]
  have : 111 ≤ P.W0N * P.c1 := by nlinarith
  nlinarith

/-- `η ≥ 7.7` (`η = e^{1+(n+0.53)/κ}`, `n ≥ 2`, `κ ≤ 2`). -/
lemma Valid.eta_ge (hP : P.Valid) : 7.7 ≤ P.eta := by
  have hn := hP.n_ge
  have hk : (P.κ : ℝ) ≤ 2 := by rcases hP.hκ with h | h <;> rw [h] <;> norm_num
  have hk0 : (0 : ℝ) < P.κ := by rcases hP.hκ with h | h <;> rw [h] <;> norm_num
  have hq : 1.265 ≤ ((P.n : ℝ) + 0.53) / P.κ := by
    rw [le_div_iff₀ hk0]; nlinarith
  have h := Real.sum_le_exp_of_nonneg (x := (2.265 : ℝ)) (by norm_num) 4
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
  norm_num at h
  unfold eta etaP
  calc (7.7 : ℝ) ≤ exp 2.265 := by linarith
    _ ≤ _ := exp_le_exp.mpr (by linarith)

end MData

/-- `ln x ≤ x/1000 + 6` for `x > 0`. -/
lemma log_le_div_thousand {x : ℝ} (hx : 0 < x) : log x ≤ x / 1000 + 6 := by
  have h1 := log_le_sub_one_of_pos (show 0 < x / 1000 by positivity)
  rw [log_div hx.ne' (by norm_num)] at h1
  have h2 : log 1000 ≤ 7 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (x := (7 : ℝ)) (by norm_num) 13
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  linarith


namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

/-- The bracket of (17.7)/(12.2): `((2n+1)/κ + 2) − 1.02((n + 0.53)/κ + 2.09) − 0.00204 ≥ 1`. -/
lemma bracket_ge (n κ : ℝ) (hn : 2 ≤ n) (hκ0 : 0 < κ) (hκ : κ ≤ 2) :
    1 ≤ ((2 * n + 1) / κ + 2) - 1.02 * ((n + 0.53) / κ + 2.09) - 0.00204 := by
  have e : ((2 * n + 1) / κ + 2) - 1.02 * ((n + 0.53) / κ + 2.09) - 0.00204 =
      (0.98 * n + 0.4594) / κ - 0.13384 := by field_simp; ring
  rw [e]
  have : 1.13384 ≤ (0.98 * n + 0.4594) / κ := by rw [le_div_iff₀ hκ0]; nlinarith
  linarith

set_option maxHeartbeats 2000000 in -- the numerical assembly
/-- **`LamSmall` from (12.2)**: if `ln|Λ| < −2^{n+1}((2n+1)/κ + 2)DG`, then `LamSmall a s ν` for
`s ≤ S`, `ν + 1 ≤ n`. -/
theorem Hyp.lamSmall_of_log (hA : A.Hyp a) {s ν : ℕ} (hs : s ≤ A.P.S) (hν : ν + 1 ≤ A.P.n)
    (hΛ : log ‖A.Lam‖ <
      -(2 ^ (A.P.n + 1) * ((2 * (A.P.n : ℝ) + 1) / A.P.κ + 2) * A.P.D * A.P.G)) :
    A.LamSmall a s ν := by
  have hP := A.hP
  unfold LamSmall
  set T := A.P.T s with hT
  set N : ℝ := ((A.P.Xset s ν).card : ℝ) * ((T : ℝ) + 1) with hN
  set η := A.P.eta with hη
  set κ : ℝ := (A.P.κ : ℝ) with hκdef
  set q : ℝ := ((A.P.n : ℝ) + 0.53) / κ with hq
  set B : ℝ := 2 ^ (A.P.n + 1) * A.P.D * A.P.G with hB
  set E := N * q + 3 * N / η + N * log (2 * exp 1) + ((2 : ℝ) ^ s)⁻¹ * (A.P.L / η) + 1 with hE
  set F := N * ((T : ℝ) + 1) + 1 with hF
  by_cases hΛ0 : ‖A.Lam‖ = 0
  · rw [hΛ0]; simp
  have hΛp : 0 < ‖A.Lam‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hΛ0)
  -- basic facts
  have hn := hP.n_ge
  have hD := hP.hD
  have hG := hP.G_pos
  have hGbig := hP.G_big
  have hL1 : 1 ≤ A.P.L := by
    unfold MData.L; rw [le_div_iff₀ hP.c1_pos]; linarith [hP.c1_le_mu]
  have hLG := hP.L_le_G
  have hCG := hP.C0N_le_G
  have hηge := hP.eta_ge
  have hκ0 : 0 < κ := by rcases hP.hκ with h | h <;> rw [hκdef, h] <;> norm_num
  have hκ2 : κ ≤ 2 := by rcases hP.hκ with h | h <;> rw [hκdef, h] <;> norm_num
  have ha := hA.ha A.j₀
  have hX1 : (1 : ℝ) ≤ (A.P.Xset s ν).card := by exact_mod_cast MData.one_le_card_Xset hP s ν
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hN1 : 1 ≤ N := by rw [hN]; nlinarith
  have hTL : (T : ℝ) ≤ A.P.L := by
    refine (hP.T_le s).trans ?_
    unfold MData.L
    have h2 : ((2 : ℝ) ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hm : 0 ≤ A.P.mu / A.P.c1 := div_nonneg hP.mu_pos.le hP.c1_pos.le
    calc ((2 : ℝ) ^ s)⁻¹ * A.P.mu / A.P.c1 = ((2 : ℝ) ^ s)⁻¹ * (A.P.mu / A.P.c1) := by ring
      _ ≤ 1 * (A.P.mu / A.P.c1) := mul_le_mul_of_nonneg_right h2 hm
      _ = A.P.mu / A.P.c1 := one_mul _
  have hDG : 0 ≤ A.P.D * A.P.G := by positivity
  -- `N ≤ 1.02B`
  have hNB : N ≤ 1.02 * B := by
    have h := (hP.eq115 s ν).2
    have h2 : (2 : ℝ) ^ ν ≤ 2 ^ (A.P.n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 3 * (T : ℝ) + 3 ≤ 0.08 * (A.P.D * A.P.G) := by
      have : A.P.G ≤ A.P.D * A.P.G := le_mul_of_one_le_left hG.le hD
      linarith
    have h4 : 4 * A.P.D * A.P.G + 3 * T + 3 ≤ 4.08 * (A.P.D * A.P.G) := by linarith
    have h5 : (2 : ℝ) ^ (A.P.n + 1) = 4 * 2 ^ (A.P.n - 1) := by
      rw [show A.P.n + 1 = (A.P.n - 1) + 2 by omega, pow_add]; ring
    have h6 : 0 ≤ 4 * A.P.D * A.P.G + 3 * T + 3 := by positivity
    calc N ≤ 2 ^ ν * (4 * A.P.D * A.P.G + 3 * T + 3) := h
      _ ≤ 2 ^ (A.P.n - 1) * (4 * A.P.D * A.P.G + 3 * T + 3) := mul_le_mul_of_nonneg_right h2 h6
      _ ≤ 2 ^ (A.P.n - 1) * (4.08 * (A.P.D * A.P.G)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 1.02 * B := by rw [hB, h5]; ring
  -- the factors
  have hRpos : 0 < A.P.R s ν := by
    unfold MData.R
    have : 0 < A.P.L := by linarith
    have := hP.eta_ge
    positivity
  have hlogR : log (A.P.R s ν) ≤ A.P.C0N + (1 + q) + log N := by
    have hRle : A.P.R s ν ≤ 2 ^ A.P.S * η * N := by
      unfold MData.R
      rw [div_le_iff₀ (by linarith)]
      have h2 : (2 : ℝ) ^ s ≤ 2 ^ A.P.S := pow_le_pow_right₀ (by norm_num) hs
      have : 0 ≤ η * N := by positivity
      calc 2 ^ s * A.P.eta * ((A.P.Xset s ν).card) * ((T : ℝ) + 1) = 2 ^ s * (η * N) := by
            rw [hN, hη]; ring
        _ ≤ 2 ^ A.P.S * (η * N) := mul_le_mul_of_nonneg_right h2 this
        _ ≤ 2 ^ A.P.S * (η * N) * A.P.L := le_mul_of_one_le_right (by positivity) hL1
        _ = 2 ^ A.P.S * η * N * A.P.L := by ring
    have hS : log ((2 : ℝ) ^ A.P.S) ≤ A.P.C0N := by
      have h1 := (MData.two_pow_S_lt hP).le.trans hP.two_Sarg_le
      have := log_le_log (by positivity) h1
      rwa [log_exp] at this
    have hlη : log η = 1 + q := by rw [hη, hq]; unfold MData.eta etaP; rw [log_exp]
    have := log_le_log hRpos hRle
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      hlη] at this
    linarith
  have hlogLa : log (A.P.L / a A.j₀) ≤ 0.5 + 2 * A.P.D + A.P.L := by
    have h53 := hA.ha53 A.j₀
    have hle : A.P.L / a A.j₀ ≤ 1.5 * A.P.D * log (exp 1 * A.P.D) * A.P.L := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right h53 (by linarith)
    have hlD := hP.logeD
    have h0 : 0 < A.P.L / a A.j₀ := by
      have : 0 < A.P.L := by linarith
      positivity
    have h1 := log_le_log h0 hle
    rw [log_mul (by positivity) (by linarith), log_mul (by positivity) (by linarith),
      log_mul (by norm_num) (by linarith)] at h1
    have e1 : log 1.5 ≤ 0.5 := by
      have := log_le_sub_one_of_pos (show (0 : ℝ) < 1.5 by norm_num); linarith
    have e2 : log A.P.D ≤ A.P.D := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have e3 : log (log (exp 1 * A.P.D)) ≤ A.P.D := by
      have h := log_le_sub_one_of_pos (show 0 < log (exp 1 * A.P.D) by linarith)
      rw [log_mul (exp_pos 1).ne' (by linarith), log_exp] at h ⊢
      have := log_le_sub_one_of_pos (show 0 < A.P.D by linarith)
      linarith
    have e4 : log A.P.L ≤ A.P.L := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    linarith
  have hEle : E ≤ N * (q + 2.09) + A.P.L + 1 := by
    have h3 : 3 * N / η ≤ 0.39 * N := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hl2 : log (2 * exp 1) ≤ 1.6932 := by
      rw [log_mul (by norm_num) (exp_pos 1).ne', log_exp]; linarith [log_two_lt_d9]
    have h4 : N * log (2 * exp 1) ≤ N * 1.6932 := mul_le_mul_of_nonneg_left hl2 (by linarith)
    have hd : ((2 : ℝ) ^ s)⁻¹ * (A.P.L / η) ≤ A.P.L := by
      have h2 : ((2 : ℝ) ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have h5 : A.P.L / η ≤ A.P.L := div_le_self (by linarith) (by linarith)
      have : 0 ≤ A.P.L / η := by positivity
      nlinarith
    rw [hE]; nlinarith
  have hFpos : 0 < F := by rw [hF]; positivity
  have hlogF : log F ≤ log N + A.P.L + 1 := by
    have hle : F ≤ N * (A.P.L + 2) := by rw [hF]; nlinarith
    have := log_le_log hFpos hle
    rw [log_mul (by linarith) (by linarith)] at this
    have : log (A.P.L + 2) ≤ A.P.L + 1 := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    linarith
  have hlogN := log_le_div_thousand (show 0 < N by linarith)
  have hbr := bracket_ge (A.P.n : ℝ) κ hn hκ0 hκ2
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hBbr : B ≤ B * (((2 * (A.P.n : ℝ) + 1) / κ + 2) - 1.02 * (q + 2.09) - 0.00204) :=
    le_mul_of_one_le_right hB0 hbr
  have hNq : N * (q + 2.09) ≤ 1.02 * B * (q + 2.09) :=
    mul_le_mul_of_nonneg_right hNB (by positivity)
  have hBG : 8 * (A.P.D * A.P.G) ≤ B := by
    have h8 : (8 : ℝ) ≤ 2 ^ (A.P.n + 1) := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (A.P.n + 1) := pow_le_pow_right₀ (by norm_num) (by have := A.hP.hn; omega)
    rw [hB, mul_assoc]; exact mul_le_mul_of_nonneg_right h8 hDG
  have hDGbig : 185000 ≤ A.P.D * A.P.G := by
    have : A.P.G ≤ A.P.D * A.P.G := le_mul_of_one_le_left hG.le hD
    linarith
  have hDle : 185000 * A.P.D ≤ A.P.D * A.P.G := by
    have := mul_le_mul_of_nonneg_left hGbig (show 0 ≤ A.P.D by linarith); linarith
  have hGle : A.P.G ≤ A.P.D * A.P.G := le_mul_of_one_le_left hG.le hD
  have hqB : 185000 * q ≤ B := by
    have hq1 : q ≤ (A.P.n : ℝ) + 0.53 := by
      rw [hq, div_le_iff₀ hκ0]
      rcases hP.hκ with h | h <;> rw [hκdef, h] <;> norm_num <;> linarith
    have hn2 : (A.P.n : ℝ) + 0.53 ≤ 2 ^ (A.P.n + 1) := by
      have h1 : (A.P.n : ℝ) < 2 ^ A.P.n := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (1 : ℝ) ≤ 2 ^ A.P.n := one_le_pow₀ (by norm_num)
      rw [pow_succ]; linarith
    have hq0 : 0 ≤ q := by rw [hq]; positivity
    have := mul_le_mul (hq1.trans hn2) hDGbig (by norm_num) (by positivity)
    rw [hB, mul_assoc]; linarith
  -- the exponent is `≤ 0`
  have hsum : log (A.P.R s ν) + log (A.P.L / a A.j₀) + log ‖A.Lam‖ + E + log F ≤ 0 := by
    have e : B * (((2 * (A.P.n : ℝ) + 1) / κ + 2) - 1.02 * (q + 2.09) - 0.00204) =
        2 ^ (A.P.n + 1) * ((2 * (A.P.n : ℝ) + 1) / κ + 2) * A.P.D * A.P.G -
          1.02 * B * (q + 2.09) - 0.00204 * B := by rw [hB]; ring
    rw [e] at hBbr
    linarith
  -- conclude
  have hLa0 : 0 < A.P.L / a A.j₀ := by
    have : 0 < A.P.L := by linarith
    positivity
  have e : A.P.R s ν * (A.P.L / a A.j₀ * ‖A.Lam‖) * exp E * F =
      exp (log (A.P.R s ν) + log (A.P.L / a A.j₀) + log ‖A.Lam‖ + E + log F) := by
    rw [exp_add (log (A.P.R s ν) + log (A.P.L / a A.j₀) + log ‖A.Lam‖ + E) (log F),
      exp_add (log (A.P.R s ν) + log (A.P.L / a A.j₀) + log ‖A.Lam‖) E,
      exp_add (log (A.P.R s ν) + log (A.P.L / a A.j₀)) (log ‖A.Lam‖),
      exp_add (log (A.P.R s ν)) (log (A.P.L / a A.j₀)), exp_log hRpos, exp_log hLa0,
      exp_log hΛp, exp_log hFpos]; ring
  rw [hE, hF] at e
  rw [e]
  rw [← hE, ← hF]
  calc exp (log (A.P.R s ν) + log (A.P.L / a A.j₀) + log ‖A.Lam‖ + E + log F) ≤ exp 0 :=
        exp_le_exp.mpr hsum
    _ = 1 := exp_zero

end AuxSetup

end Matveev
