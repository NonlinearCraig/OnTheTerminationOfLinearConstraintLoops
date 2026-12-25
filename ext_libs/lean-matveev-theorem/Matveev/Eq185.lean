module

public import Matveev.Half18b
public import Matveev.LamSmall
public import Matveev.Div18

/-!
# The extrapolation to the half-integers ([M] (18.1), (18.5))

Blueprint M6c5e–f. Parameter facts for `N = |𝒳_{s,n}|(T_s + 1)` and `B = 2^{n+1}DG`:
* `2B ≤ N ≤ 2.04B` (`Valid.N185_ge`, `Valid.N185_le`);
* `ln(R_{s,n}/2) ≤ C₀ + 1 + q + ln N` (`Valid.log_Rhalf_le`);
* the `(n, κ)` inequality of the `Δ₂` budget, `2.04(n + 0.525 + 1.195κ) + 0.05 ≤ 1.14(2n + 1 + 2κ)`
  (`budget185`).
-/

@[expose] public section

open Real Finset

namespace Matveev

namespace MData

variable {P : MData}

/-- `2^{n+2}DG ≤ |𝒳_{s,n}|(T_s + 1)`. -/
lemma Valid.N185_ge (hP : P.Valid) (s : ℕ) :
    2 ^ (P.n + 2) * P.D * P.G ≤ (P.Xset s P.n).card * ((P.T s : ℝ) + 1) :=
  (hP.eq115 s P.n).1

/-- `|𝒳_{s,n}|(T_s + 1) ≤ 2.04·2^{n+1}DG`. -/
lemma Valid.N185_le (hP : P.Valid) (s : ℕ) :
    (P.Xset s P.n).card * ((P.T s : ℝ) + 1) ≤ 2.04 * (2 ^ (P.n + 1) * P.D * P.G) := by
  have h := (hP.eq115 s P.n).2
  have hD := hP.hD
  have hG := hP.G_pos
  have hL1 : 1 ≤ P.L := by unfold L; rw [le_div_iff₀ hP.c1_pos]; linarith [hP.c1_le_mu]
  have hLG := hP.L_le_G
  have hTL : (P.T s : ℝ) ≤ P.L := by
    refine (hP.T_le s).trans ?_
    unfold L
    have h2 : ((2 : ℝ) ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hm : 0 ≤ P.mu / P.c1 := div_nonneg hP.mu_pos.le hP.c1_pos.le
    calc ((2 : ℝ) ^ s)⁻¹ * P.mu / P.c1 = ((2 : ℝ) ^ s)⁻¹ * (P.mu / P.c1) := by ring
      _ ≤ 1 * (P.mu / P.c1) := mul_le_mul_of_nonneg_right h2 hm
      _ = P.mu / P.c1 := one_mul _
  have h3 : 3 * (P.T s : ℝ) + 3 ≤ 0.08 * (P.D * P.G) := by
    have : P.G ≤ P.D * P.G := le_mul_of_one_le_left hG.le hD
    linarith
  have h5 : (2 : ℝ) ^ (P.n + 1) = 2 * 2 ^ P.n := by rw [pow_succ]; ring
  have h6 : (0 : ℝ) ≤ 2 ^ P.n := by positivity
  calc (P.Xset s P.n).card * ((P.T s : ℝ) + 1) ≤ 2 ^ P.n * (4 * P.D * P.G + 3 * P.T s + 3) := h
    _ ≤ 2 ^ P.n * (4.08 * (P.D * P.G)) := by
        apply mul_le_mul_of_nonneg_left _ h6; linarith
    _ = 2.04 * (2 ^ (P.n + 1) * P.D * P.G) := by rw [h5]; ring

/-- `ln(R_{s,n}/2) ≤ C₀ + 1 + q + ln N`, `q = (n + 0.53)/κ`, `N = |𝒳_{s,n}|(T_s + 1)`. -/
lemma Valid.log_Rhalf_le (hP : P.Valid) {s : ℕ} (hs : s ≤ P.S) :
    log (P.R s P.n / 2) ≤ P.C0N + (1 + ((P.n : ℝ) + 0.53) / P.κ) +
      log ((P.Xset s P.n).card * ((P.T s : ℝ) + 1)) := by
  have hL1 : 1 ≤ P.L := by unfold L; rw [le_div_iff₀ hP.c1_pos]; linarith [hP.c1_le_mu]
  have hη0 : 0 < P.eta := by unfold eta etaP; positivity
  have hX1 : (1 : ℝ) ≤ (P.Xset s P.n).card := by exact_mod_cast one_le_card_Xset hP s P.n
  have hN0 : 0 < (P.Xset s P.n).card * ((P.T s : ℝ) + 1) := by positivity
  have hRpos : 0 < P.R s P.n / 2 := by unfold R; positivity
  have hRle : P.R s P.n / 2 ≤ 2 ^ P.S * P.eta * ((P.Xset s P.n).card * ((P.T s : ℝ) + 1)) := by
    unfold R
    have h2 : (2 : ℝ) ^ s ≤ 2 ^ P.S := pow_le_pow_right₀ (by norm_num) hs
    have h0 : 0 ≤ P.eta * ((P.Xset s P.n).card * ((P.T s : ℝ) + 1)) := by positivity
    rw [div_div, div_le_iff₀ (by positivity)]
    calc 2 ^ s * P.eta * ((P.Xset s P.n).card) * ((P.T s : ℝ) + 1)
        = 2 ^ s * (P.eta * ((P.Xset s P.n).card * ((P.T s : ℝ) + 1))) := by ring
      _ ≤ 2 ^ P.S * (P.eta * ((P.Xset s P.n).card * ((P.T s : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right h2 h0
      _ ≤ 2 ^ P.S * (P.eta * ((P.Xset s P.n).card * ((P.T s : ℝ) + 1))) * (P.L * 2) := by
          apply le_mul_of_one_le_right (by positivity); linarith
      _ = _ := by ring
  have hS : log ((2 : ℝ) ^ P.S) ≤ P.C0N := by
    have h1 := (two_pow_S_lt hP).le.trans hP.two_Sarg_le
    have := log_le_log (by positivity) h1
    rwa [log_exp] at this
  have hlη : log P.eta = 1 + ((P.n : ℝ) + 0.53) / P.κ := by unfold eta etaP; rw [log_exp]
  have := log_le_log hRpos hRle
  rw [log_mul (by positivity) hN0.ne', log_mul (by positivity) hη0.ne', hlη] at this
  linarith

end MData

/-- **The `Δ₂` budget of §18**: `2.04(n + 0.525 + 1.195κ) + 0.05 ≤ 1.14(2n + 1 + 2κ)`. -/
lemma budget185 {n κ : ℝ} (hn : 2 ≤ n) (hκ : κ ≤ 2) :
    2.04 * (n + 0.525 + 1.195 * κ) + 0.05 ≤ 1.14 * (2 * n + 1 + 2 * κ) := by
  nlinarith

end Matveev
