module

public import Matveev.Eq185
public import Matveev.Induction17
set_option linter.style.haveILetI false

/-!
# `Φ_s` vanishes at the half-integers ([M] (18.1))

Blueprint M6c5e–f. If (17.1) holds at `(s, n)` (`Van s n`), `s + 1 ≤ S`, `x = 2y + 1 ∈ 𝒳_{s+1,0}` and
`‖m̃‖ ≤ M_{s+1}`, then `Φ'_s(x/2, m̃) = 0` in `K_n` (`Hyp.phiHalf_eq_zero`), under
`ln|Λ| < −1.14·2^{n+1}((2n+1)/κ + 2)DG` (see `m6c.md`, "the `Δ₂` budget of §18").

The proof is `zero_test_gen` over `K_n`, with the interpolation `fS_add_delta0_le` from the nodes
`𝒳_{s,n}` (`δ = 1`) at `z = x/2`, radius `ρ = R_{s,n}/2` and `z₀ = |𝒳_{s,n}|/2`. With
`N = |𝒳_{s,n}|(T_s+1)`: the circle term is `Y₁ ≤ 2e·e^{−N(q+½)}` (`ρ·2^{−s}L/η = N/2`,
`z₀/ρ ≤ 1/η`), and the node and substitution terms are `Y₂ + Y₃ ≤ W e^{N + 3N/(2η) + d + 1}(N(T+1) + 1)`
with `W = ρ(L/a_{j₀})|Λ|`. Against `Σ_w expBH ≤ nN` and `[K_n:ℚ](ln c + ½ln J + nε₁G) ≤ 0.525N`,
each case closes: the first with margin `≈ N/2`, the second by `budget185`.
-/

@[expose] public section

open Real Finset Height AdmissibleAbsValues

namespace Matveev

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

set_option maxHeartbeats 2000000 in -- the full assembly of (18.1)
/-- **`Φ_s` vanishes at the half-integers** ([M] (18.1)). -/
theorem Hyp.phiHalf_eq_zero (hA : A.Hyp a) (B : HalfData A.σ A.α A.ℓ) {s : ℕ}
    (hs : s + 1 ≤ A.P.S) (hp : A.p ≠ 0)
    (hLp : log (wLen (fun u ↦ (A.P.qw u)⁻¹) A.p) ≤ A.P.D * (A.P.n * A.P.e1 * A.P.G))
    (hL₀c : (A.L₀.card : ℝ) ≤ A.P.Xc + 1) (hκ : A.kapSigma = A.P.κ)
    (hΛ : log ‖A.Lam‖ <
      -(1.14 * (2 ^ (A.P.n + 1) * ((2 * (A.P.n : ℝ) + 1) / A.P.κ + 2) * A.P.D * A.P.G)))
    (hind : A.Van s A.P.n) (y : ℤ) (hy : 2 * y + 1 ∈ A.P.Xset (s + 1) 0) (m : ι → ℕ)
    (hm : ((∑ j, m j : ℕ) : ℤ) ≤ A.P.Mnu (s + 1) 0) :
    A.phiHalf B s y m = 0 := by
  classical
  have hP := A.hP
  have hsS : s < A.P.S := by omega
  have hn := hP.n_ge
  have hn0 : A.P.n ≠ 0 := by have := hP.hn; omega
  -- notation
  set X := (A.P.Xset s A.P.n).card with hXdef
  set T := A.P.T s with hTdef
  set N : ℝ := (X : ℝ) * ((T : ℝ) + 1) with hN
  set R := A.P.R s A.P.n with hRdef
  set ρ := R / 2 with hρdef
  set η := A.P.eta with hηdef
  set d := ((2 : ℝ) ^ s)⁻¹ * (A.P.L / η) with hd
  set k := A.P.L / a A.j₀ * ‖A.Lam‖ with hk
  set W := ρ * k with hW
  set κ : ℝ := (A.P.κ : ℝ) with hκdef
  set q : ℝ := ((A.P.n : ℝ) + 0.53) / κ with hq
  set Bb : ℝ := 2 ^ (A.P.n + 1) * A.P.D * A.P.G with hBb
  set z : ℝ := ((2 * y + 1 : ℤ) : ℝ) / 2 with hz
  set z₀ : ℝ := (X : ℝ) / 2 with hz₀
  -- basic facts
  have hL1 : 1 ≤ A.P.L := by
    unfold MData.L; rw [le_div_iff₀ hP.c1_pos]; linarith [hP.c1_le_mu]
  have hLpos : 0 < A.P.L := by linarith
  have hκ0 : 0 < κ := by rcases hP.hκ with h | h <;> rw [hκdef, h] <;> norm_num
  have hκ2 : κ ≤ 2 := by rcases hP.hκ with h | h <;> rw [hκdef, h] <;> norm_num
  have hη0 : 0 < η := by rw [hηdef]; unfold MData.eta etaP; positivity
  have hηge : 7.7 ≤ η := hP.eta_ge
  have hlogη : log η = 1 + q := by rw [hηdef, hq]; unfold MData.eta etaP; rw [log_exp]
  have ha0 := hA.ha A.j₀
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hX1 : 1 ≤ X := MData.one_le_card_Xset hP s A.P.n
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX1
  have hT1 : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hN0 : 0 < N := by rw [hN]; positivity
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have hN1g : 1 ≤ N := by
    rw [hN]; exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hX1) (by linarith)
  have hLT : A.P.L < 2 ^ s * ((T : ℝ) + 1) := by
    have h := MData.lt_T_add_one (P := A.P) s
    have e : ((2 : ℝ) ^ s)⁻¹ * A.P.mu / A.P.c1 = ((2 : ℝ) ^ s)⁻¹ * A.P.L := by
      unfold MData.L; ring
    rw [e, inv_mul_lt_iff₀ (by positivity)] at h
    exact h
  have hRdef' : R = 2 ^ s * η * X * ((T : ℝ) + 1) / A.P.L := by rw [hRdef]; unfold MData.R; rfl
  have hRd : ρ * d = N / 2 := by rw [hρdef, hRdef', hd, hN]; field_simp
  have hXR : (X : ℝ) * η ≤ R := by
    rw [hRdef', le_div_iff₀ hLpos]
    have : (X : ℝ) * η * A.P.L ≤ (X : ℝ) * η * (2 ^ s * ((T : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hLT.le (by positivity)
    linarith
  have hz₀η : z₀ * η ≤ ρ := by rw [hz₀, hρdef]; linarith
  have hz₀pos : 0 < z₀ := by rw [hz₀]; positivity
  have hz₀lt : z₀ < ρ := by nlinarith
  have hρpos : 0 < ρ := by linarith
  have hzz : |z| ≤ z₀ := by
    have h := hP.abs_lt_card_half s hy
    rw [hz, hz₀, abs_div, abs_two]; linarith
  have hzρ : |z| ≤ ρ := by linarith
  have hz4 : |z| ≤ 2 * A.P.X s := by
    have h := hP.abs_le_four_X s hy
    rw [hz, abs_div, abs_two]; linarith
  -- the nodes
  have hδ1 : MData.nodeδ s A.P.n = 1 := by unfold MData.nodeδ; simp [hn0]
  have hMpos := MData.Mnu_pos hP s (le_refl A.P.n)
  set M : ℕ := (A.P.Mnu s A.P.n).toNat with hMdef
  have hMc : (M : ℤ) = A.P.Mnu s A.P.n := Int.toNat_of_nonneg hMpos.le
  have hM0 : M ≤ A.P.M0 := by have := MData.Mnu_le_M0 hP s A.P.n; omega
  have hnodes : ∀ k' < X, ∃ x : ℤ, (x : ℝ) = apPt X 1 k' ∧
      ∀ m' : ι → ℕ, ∑ j, m' j ≤ M → A.phiS s x m' = 0 := by
    intro k' hk'
    obtain ⟨x, hx, hxX⟩ := MData.nodes_mem (P := A.P) s A.P.n hk'
    rw [hδ1] at hx
    refine ⟨x, hx, fun m' hm' ↦ hind x hxX m' ?_⟩
    rw [← hMc]; exact_mod_cast hm'
  have hmT : ∑ j, m j + T ≤ M := by
    have h := MData.Mnu_succ_zero (P := A.P) s
    have : ((∑ j, m j : ℕ) : ℤ) + T ≤ M := by rw [hMc]; rw [h] at hm; linarith
    exact_mod_cast this
  have hzn : ∀ k' < X, z ≠ apPt X 1 k' := by
    intro k' hk' h
    obtain ⟨x, hx, -⟩ := MData.nodes_mem (P := A.P) s A.P.n hk'
    rw [hδ1] at hx
    rw [← hx, hz] at h
    have h2 : ((2 * y + 1 : ℤ) : ℝ) = ((2 * x : ℤ) : ℝ) := by push_cast at h ⊢; linarith
    have h3 : 2 * y + 1 = 2 * x := by exact_mod_cast h2
    omega
  -- the analytic bound at `z = x/2`
  have hY := hA.fS_add_delta0_le (hP.polyOK_half (by omega)) M hM0 X T hX1 one_pos
    (by norm_num) hnodes m hmT hzn hzz (by rw [hz₀]; ring_nf; rfl) hz₀lt
  set Y₁ := ρ / (ρ - z₀) * ((z₀ / ρ) ^ (X * (T + 1)) * exp (ρ * (d + k))) with hY₁
  set Y₂ := X * ((T : ℝ) + 1) * (((T : ℝ) + 1) * (exp (z₀ * d) * exp d * A.errX a s z₀) *
    (2 * exp 1 * z₀ / (1 * X)) ^ (X * (T + 1))) with hY₂
  set Y₃ := exp (z₀ * d) * A.errX a s z₀ with hY₃
  set Yt := Y₁ + Y₂ + Y₃ with hYt
  have hNc : ((X * (T + 1) : ℕ) : ℝ) = N := by rw [hN]; push_cast; ring
  -- `ln(L/a_{j₀}) ≤ 0.5 + 2D + L` and `ln ρ ≤ C₀ + 1 + q + ln N`
  have hD := hP.hD
  have hlogLa : log (A.P.L / a A.j₀) ≤ 0.5 + 2 * A.P.D + A.P.L := by
    have h53 := hA.ha53 A.j₀
    have hle : A.P.L / a A.j₀ ≤ 1.5 * A.P.D * log (exp 1 * A.P.D) * A.P.L := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right h53 (by linarith)
    have hlD := hP.logeD
    have h0 : 0 < A.P.L / a A.j₀ := by positivity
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
  have hlogρ : log ρ ≤ A.P.C0N + (1 + q) + log N := by
    have h := hP.log_Rhalf_le (show s ≤ A.P.S by omega)
    rw [← hRdef, ← hρdef, ← hN] at h
    exact h
  have hlogN := log_le_div_thousand hN0
  -- parameter sizes
  have hG := hP.G_pos
  have hGbig := hP.G_big
  have hLG := hP.L_le_G
  have hCG := hP.C0N_le_G
  have hNle : N ≤ 2.04 * Bb := by rw [hN, hBb]; exact hP.N185_le s
  have hNge : 2 * Bb ≤ N := by
    have h := hP.N185_ge s
    rw [← hN] at h
    have e : 2 ^ (A.P.n + 2) * A.P.D * A.P.G = 2 * Bb := by rw [hBb, pow_succ]; ring
    linarith
  have hDG0 : 0 ≤ A.P.D * A.P.G := by positivity
  have hBG : 8 * (A.P.D * A.P.G) ≤ Bb := by
    have h8 : (8 : ℝ) ≤ 2 ^ (A.P.n + 1) := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (A.P.n + 1) := pow_le_pow_right₀ (by norm_num) (by have := A.hP.hn; omega)
    rw [hBb, mul_assoc]; exact mul_le_mul_of_nonneg_right h8 hDG0
  have hDGbig : 185000 ≤ A.P.D * A.P.G := by
    have : A.P.G ≤ A.P.D * A.P.G := le_mul_of_one_le_left hG.le hD
    linarith
  have hGle : A.P.G ≤ A.P.D * A.P.G := le_mul_of_one_le_left hG.le hD
  have hDle : 185000 * A.P.D ≤ A.P.D * A.P.G := by
    have := mul_le_mul_of_nonneg_left hGbig (show 0 ≤ A.P.D by linarith); linarith
  have hqB : 185000 * q ≤ Bb := by
    have hq1 : q ≤ (A.P.n : ℝ) + 0.53 := by
      rw [hq, div_le_iff₀ hκ0]
      rcases hP.hκ with h | h <;> rw [hκdef, h] <;> norm_num <;> linarith
    have hn2 : (A.P.n : ℝ) + 0.53 ≤ 2 ^ (A.P.n + 1) := by
      have h1 : (A.P.n : ℝ) < 2 ^ A.P.n := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (1 : ℝ) ≤ 2 ^ A.P.n := one_le_pow₀ (by norm_num)
      rw [pow_succ]; linarith
    have hq0 : 0 ≤ q := by rw [hq]; positivity
    have := mul_le_mul (hq1.trans hn2) hDGbig (by norm_num) (by positivity)
    rw [hBb, mul_assoc]; linarith
  have hκq : κ * q = (A.P.n : ℝ) + 0.53 := by rw [hq]; field_simp
  have hκ1 : 1 ≤ κ := by rcases hP.hκ with h | h <;> rw [hκdef, h] <;> norm_num
  -- `W ≤ 1` and `ln W`
  have hΛκ : κ * log ‖A.Lam‖ <
      -(1.14 * (Bb * (2 * (A.P.n : ℝ) + 1 + 2 * κ))) := by
    have h := mul_lt_mul_of_pos_left hΛ hκ0
    have e : κ * -(1.14 * (2 ^ (A.P.n + 1) * ((2 * (A.P.n : ℝ) + 1) / κ + 2) * A.P.D * A.P.G)) =
        -(1.14 * (Bb * (2 * (A.P.n : ℝ) + 1 + 2 * κ))) := by rw [hBb]; field_simp
    rw [e] at h; exact h
  have hlogW : 0 < W → log W ≤ A.P.C0N + (1 + q) + log N + (0.5 + 2 * A.P.D + A.P.L) +
      log ‖A.Lam‖ := by
    intro hW0
    have hΛ0 : 0 < ‖A.Lam‖ := by
      rcases (norm_nonneg A.Lam).lt_or_eq with h | h
      · exact h
      · rw [hW, hk, ← h] at hW0; simp at hW0
    rw [hW, hk, log_mul hρpos.ne' (by positivity), log_mul (by positivity) hΛ0.ne']
    linarith
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hW1 : W ≤ 1 := by
    rcases hW0.lt_or_eq with hpos | h0
    · have h := hlogW hpos
      have hneg : log W ≤ 0 := by
        have : κ * (A.P.C0N + (1 + q) + log N + (0.5 + 2 * A.P.D + A.P.L)) ≤
            2 * (A.P.C0N + (1 + q) + log N + (0.5 + 2 * A.P.D + A.P.L)) := by
          apply mul_le_mul_of_nonneg_right hκ2
          have := Real.log_nonneg hN1g
          have : 0 ≤ q := by rw [hq]; positivity
          have := hP.C0N_pos
          linarith
        have hk2 : κ * log W ≤ κ * (A.P.C0N + (1 + q) + log N + (0.5 + 2 * A.P.D + A.P.L) +
            log ‖A.Lam‖) := mul_le_mul_of_nonneg_left h hκ0.le
        have hCst : 2 * (A.P.C0N + (1 + q) + log N + (0.5 + 2 * A.P.D + A.P.L)) ≤ Bb := by
          have hl := hlogN
          linarith
        have h7 : 7 * Bb ≤ Bb * (2 * (A.P.n : ℝ) + 1 + 2 * κ) := by
          have hB0 : 0 ≤ Bb := by rw [hBb]; positivity
          have : (7 : ℝ) ≤ 2 * (A.P.n : ℝ) + 1 + 2 * κ := by linarith
          have := mul_le_mul_of_nonneg_left this hB0
          linarith
        have hkm : κ * (A.P.C0N + (1 + q) + log N + (0.5 + 2 * A.P.D + A.P.L) +
            log ‖A.Lam‖) = κ * (A.P.C0N + (1 + q) + log N + (0.5 + 2 * A.P.D + A.P.L)) +
            κ * log ‖A.Lam‖ := by ring
        have hneg' : κ * log W < 0 := by
          have hB0 : 0 ≤ Bb := by rw [hBb]; positivity
          linarith
        by_contra hc; push Not at hc
        have := mul_pos hκ0 hc
        linarith
      calc W = exp (log W) := (exp_log hpos).symm
        _ ≤ exp 0 := exp_le_exp.mpr hneg
        _ = 1 := exp_zero
    · rw [← h0]; norm_num
  -- `Y₁ ≤ 2e^{−N(q+½)}e`
  have hz₀ρ' : z₀ / ρ ≤ η⁻¹ := by
    rw [div_le_iff₀ hρpos, inv_mul_eq_div, le_div_iff₀ hη0]; linarith
  have hY₁le : Y₁ ≤ 2 * exp 1 * exp (-(N * (q + 1 / 2))) := by
    have h1 : ρ / (ρ - z₀) ≤ 2 := by
      have h2z : z₀ * 2 ≤ z₀ * η := mul_le_mul_of_nonneg_left (by linarith) hz₀pos.le
      rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : (z₀ / ρ) ^ (X * (T + 1)) ≤ exp (-(N * (1 + q))) := by
      calc (z₀ / ρ) ^ (X * (T + 1)) ≤ η⁻¹ ^ (X * (T + 1)) :=
            pow_le_pow_left₀ (by positivity) hz₀ρ' _
        _ = exp (-(N * (1 + q))) := by
            rw [inv_pow, ← exp_log hη0, ← exp_natCast_mul, ← exp_neg, hlogη, hNc]
    have h3 : exp (ρ * (d + k)) ≤ exp (N / 2) * exp 1 := by
      rw [← exp_add]; apply exp_le_exp.mpr
      rw [mul_add, hRd]; linarith
    have e : exp (-(N * (1 + q))) * (exp (N / 2) * exp 1) = exp 1 * exp (-(N * (q + 1 / 2))) := by
      rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
    calc Y₁ ≤ 2 * (exp (-(N * (1 + q))) * (exp (N / 2) * exp 1)) := by
          rw [hY₁]; gcongr
      _ = 2 * exp 1 * exp (-(N * (q + 1 / 2))) := by rw [e]; ring
  -- `Y₂ + Y₃ ≤ W e^{K₂}(N(T+1) + 1)`
  have hz₀d : z₀ * d ≤ N / (2 * η) := by
    have : z₀ ≤ ρ / η := by rw [le_div_iff₀ hη0]; exact hz₀η
    have h := mul_le_mul_of_nonneg_right this hd0
    have e : ρ / η * d = N / (2 * η) := by rw [div_mul_eq_mul_div, hRd]; field_simp
    linarith
  have hErr : A.errX a s z₀ ≤ exp (N / η) * (W * exp 1) := by
    unfold errX
    rw [abs_of_nonneg hz₀pos.le]
    have e1 : z₀ * (A.P.L / a A.j₀) * ‖A.Lam‖ = z₀ * k := by rw [hk]; ring
    rw [e1, ← hd]
    have h1 : z₀ * (2 * d) ≤ N / η := by
      have : z₀ * (2 * d) = 2 * (z₀ * d) := by ring
      rw [this]
      have : 2 * (N / (2 * η)) = N / η := by field_simp
      linarith
    have hz₀k : z₀ * k ≤ W := by rw [hW]; exact mul_le_mul_of_nonneg_right hz₀lt.le hk0
    have h0 : 0 ≤ z₀ * k := by positivity
    gcongr
    exact hW1.trans' hz₀k
  set K₂ := N + 3 * N / (2 * η) + d + 1 with hK₂
  have hY23 : Y₂ + Y₃ ≤ W * exp K₂ * (N * ((T : ℝ) + 1) + 1) := by
    have he : (2 * exp 1 * z₀ / (1 * X)) ^ (X * (T + 1)) = exp N := by
      have : 2 * exp 1 * z₀ / (1 * X) = exp 1 := by rw [hz₀]; field_simp
      rw [this, ← exp_natCast_mul, hNc, mul_one]
    have hE0 : 0 ≤ A.errX a s z₀ := by
      have := A.hP.L_nonneg
      unfold errX; rw [abs_of_nonneg hz₀pos.le]; positivity
    have hcore : exp (z₀ * d) * exp d * A.errX a s z₀ ≤ W * exp (3 * N / (2 * η) + d + 1) := by
      have h1 : exp (z₀ * d) ≤ exp (N / (2 * η)) := exp_le_exp.mpr hz₀d
      have e : exp (N / (2 * η)) * exp d * (exp (N / η) * (W * exp 1)) =
          W * exp (3 * N / (2 * η) + d + 1) := by
        rw [show 3 * N / (2 * η) + d + 1 = N / (2 * η) + d + N / η + 1 by field_simp; ring,
          exp_add, exp_add, exp_add]; ring
      calc exp (z₀ * d) * exp d * A.errX a s z₀
          ≤ exp (N / (2 * η)) * exp d * (exp (N / η) * (W * exp 1)) := by gcongr
        _ = _ := e
    have hY₂le : Y₂ ≤ N * ((T : ℝ) + 1) * (W * exp K₂) := by
      rw [hY₂, he, ← hN]
      have e : W * exp K₂ = W * exp (3 * N / (2 * η) + d + 1) * exp N := by
        rw [hK₂, show N + 3 * N / (2 * η) + d + 1 = (3 * N / (2 * η) + d + 1) + N by ring,
          exp_add]; ring
      rw [e]
      have : 0 ≤ N * ((T : ℝ) + 1) := by positivity
      calc N * (((T : ℝ) + 1) * (exp (z₀ * d) * exp d * A.errX a s z₀) * exp N)
          = N * ((T : ℝ) + 1) * (exp (z₀ * d) * exp d * A.errX a s z₀) * exp N := by ring
        _ ≤ N * ((T : ℝ) + 1) * (W * exp (3 * N / (2 * η) + d + 1)) * exp N := by gcongr
        _ = _ := by ring
    have hY₃le : Y₃ ≤ W * exp K₂ := by
      rw [hY₃]
      have h1 : exp (z₀ * d) * A.errX a s z₀ ≤ exp (z₀ * d) * exp d * A.errX a s z₀ := by
        have h1d := one_le_exp hd0
        have h0 : 0 ≤ exp (z₀ * d) * A.errX a s z₀ := by positivity
        have := le_mul_of_one_le_right h0 h1d
        calc exp (z₀ * d) * A.errX a s z₀ ≤ exp (z₀ * d) * A.errX a s z₀ * exp d := this
          _ = exp (z₀ * d) * exp d * A.errX a s z₀ := by ring
      have h2 : W * exp (3 * N / (2 * η) + d + 1) ≤ W * exp K₂ := by
        gcongr; rw [hK₂]; linarith
      linarith
    have e : W * exp K₂ * (N * ((T : ℝ) + 1) + 1) =
        N * ((T : ℝ) + 1) * (W * exp K₂) + W * exp K₂ := by ring
    linarith
  -- the parts outside `σ'`
  haveI : Nonempty (Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) := ⟨(0, ⟨A.v₀, hA.hv₀⟩)⟩
  set DL : ℝ := (Module.finrank ℚ B.halfField : ℝ) with hDL
  have hDLle : DL ≤ 2 ^ A.P.n * A.P.D := by
    have h := B.finrank_halfField_le
    have hr : B.r ≤ A.P.n := by rw [hA.hn]; exact B.hr
    have h2 : (2 : ℝ) ^ B.r ≤ 2 ^ A.P.n := pow_le_pow_right₀ (by norm_num) hr
    have : (DL : ℝ) ≤ 2 ^ B.r * A.P.D := by
      rw [hDL, hA.hD]; exact_mod_cast h
    have hD0 : 0 ≤ A.P.D := by linarith
    have := mul_le_mul_of_nonneg_right h2 hD0
    linarith
  have hDL0 : 0 < DL := by rw [hDL]; exact_mod_cast Module.finrank_pos
  have hD0 : 0 < A.P.D := by linarith
  -- `Σ_w expBH ≤ nN`
  have hEt : (Module.finrank ℚ B.halfField : ℝ) / A.P.D *
      (A.P.n * (|z| * (((2 : ℝ) ^ s)⁻¹ * A.P.L))) ≤ A.P.n * N := by
    have hcard := MData.card_Xset_nat (P := A.P) s A.P.n
    simp only [hn0, ↓reduceIte] at hcard
    have hXbig : (2 : ℝ) ^ (A.P.n + 1) * A.P.X s ≤ X := by
      rw [hXdef, hcard]; push_cast; linarith
    have h1 : ((2 : ℝ) ^ s)⁻¹ * A.P.L ≤ (T : ℝ) + 1 := by
      rw [inv_mul_le_iff₀ (by positivity)]; exact hLT.le
    have hq : DL / A.P.D ≤ 2 ^ A.P.n := by rw [div_le_iff₀ hD0]; linarith
    have hq0 : 0 ≤ DL / A.P.D := by positivity
    have h2 : |z| * (((2 : ℝ) ^ s)⁻¹ * A.P.L) ≤ 2 * A.P.X s * ((T : ℝ) + 1) :=
      mul_le_mul hz4 h1 (by positivity) (by positivity)
    have hn0' : (0 : ℝ) ≤ A.P.n := by positivity
    calc DL / A.P.D * (A.P.n * (|z| * (((2 : ℝ) ^ s)⁻¹ * A.P.L)))
        ≤ 2 ^ A.P.n * (A.P.n * (2 * A.P.X s * ((T : ℝ) + 1))) := by gcongr
      _ = A.P.n * ((2 : ℝ) ^ (A.P.n + 1) * A.P.X s * ((T : ℝ) + 1)) := by rw [pow_succ]; ring
      _ ≤ A.P.n * N := by
          rw [hN]; gcongr
  -- `D_L(ln c + ln √J) + D_L nε₁G ≤ 0.525N`
  have hne1 := hP.two_n_e1_le
  have he1 := hP.e1_pos
  have hlogc : log A.cTerm ≤ 2 * A.P.G + 0.4 * (A.P.e1 * A.P.G) := by
    have hle : A.cTerm ≤ exp (2 * A.P.G + 0.4 * (A.P.e1 * A.P.G)) := by
      unfold cTerm
      rw [show 2 * A.P.G + 0.4 * (A.P.e1 * A.P.G) = A.P.G + 0.4 * (A.P.e1 * A.P.G) + A.P.G by
        ring, exp_add, exp_add]
      have : 0 ≤ exp A.P.G * exp (0.4 * (A.P.e1 * A.P.G)) * exp A.P.G := by positivity
      calc 0.01 * exp A.P.G * (1.6 * exp (0.4 * (A.P.e1 * A.P.G)) * exp A.P.G)
          = 0.016 * (exp A.P.G * exp (0.4 * (A.P.e1 * A.P.G)) * exp A.P.G) := by ring
        _ ≤ 1 * (exp A.P.G * exp (0.4 * (A.P.e1 * A.P.G)) * exp A.P.G) := by gcongr; norm_num
        _ = _ := by ring
    have := log_le_log A.cTerm_pos hle
    rwa [log_exp] at this
  have hlogJ : log √(Fintype.card (Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) : ℝ) ≤
      (2 * A.P.n - 1) * (A.P.e1 * A.P.G) / 2 := by
    have hJ : (Fintype.card (Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) : ℝ) =
        ((A.P.L0 : ℝ) + 1) * A.L₀.card := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]; push_cast; ring
    have hJle := hP.J_le (Nat.cast_nonneg _) hL₀c
    rw [← hJ] at hJle
    have hJ0 : (0 : ℝ) < Fintype.card (Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) := by
      exact_mod_cast Fintype.card_pos
    rw [log_sqrt hJ0.le]
    have := log_le_log hJ0 hJle
    rw [log_exp] at this
    linarith
  have hDt : DL * (log A.cTerm + log √(Fintype.card (Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) : ℝ)) +
      DL * (A.P.n * A.P.e1 * A.P.G) ≤ 0.525 * N := by
    have hp1 : (2 * (A.P.n : ℝ) - 0.1) * A.P.e1 * A.P.G ≤ 0.1 * A.P.G :=
      mul_le_mul_of_nonneg_right hne1 hG.le
    have h1 : log A.cTerm + log √(Fintype.card (Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) : ℝ) +
        A.P.n * A.P.e1 * A.P.G ≤ 2.1 * A.P.G := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hDL0.le
    have h3 : DL * (2.1 * A.P.G) ≤ 2 ^ A.P.n * A.P.D * (2.1 * A.P.G) :=
      mul_le_mul_of_nonneg_right hDLle (by positivity)
    have h4 : (2 : ℝ) ^ (A.P.n + 2) * A.P.D * A.P.G ≤ N := by
      rw [hN]; exact hP.N185_ge s
    have e : (2 : ℝ) ^ (A.P.n + 2) = 4 * 2 ^ A.P.n := by rw [pow_add]; ring
    rw [e] at h4
    have e2 : DL * (log A.cTerm + log √(Fintype.card (Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) : ℝ)) +
        DL * (A.P.n * A.P.e1 * A.P.G) = DL * (log A.cTerm +
          log √(Fintype.card (Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) : ℝ) +
          A.P.n * A.P.e1 * A.P.G) := by ring
    rw [e2]
    linarith
  -- `ln ‖p‖` over `K_n`
  have hpL : (fun u ↦ A.ιL B (A.p u)) ≠ 0 := by
    intro h0
    apply hp
    funext u
    have := congrFun h0 u
    simpa using this
  have hLpL : log (wLen (fun u ↦ (A.P.qw u)⁻¹) (fun u ↦ A.ιL B (A.p u))) ≤
      DL * (A.P.n * A.P.e1 * A.P.G) := by
    have hw : ∀ u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}, 0 < (A.P.qw u)⁻¹ :=
      fun u ↦ inv_pos.mpr (exp_pos _)
    have hpos1 := wLen_pos (fun u ↦ (A.P.qw u)⁻¹) hw hpL
    have hpos2 := wLen_pos (fun u ↦ (A.P.qw u)⁻¹) hw hp
    have hbc := wLen_ringHom (A.ιL B) (fun u ↦ (A.P.qw u)⁻¹) A.p
    have hl := congrArg log hbc
    rw [log_pow, log_pow] at hl
    rw [← hA.hD] at hl
    have hfin : (Module.finrank ℚ B.halfField : ℝ) = DL := rfl
    rw [hfin] at hl
    have h2 : A.P.D * log (wLen (fun u ↦ (A.P.qw u)⁻¹) fun u ↦ A.ιL B (A.p u)) ≤
        A.P.D * (DL * (A.P.n * A.P.e1 * A.P.G)) := by
      rw [hl]
      calc DL * log (wLen (fun u ↦ (A.P.qw u)⁻¹) A.p) ≤ DL * (A.P.D * (A.P.n * A.P.e1 * A.P.G)) :=
            mul_le_mul_of_nonneg_left hLp hDL0.le
        _ = A.P.D * (DL * (A.P.n * A.P.e1 * A.P.G)) := by ring
    exact le_of_mul_le_mul_left h2 hD0
  -- the bound at `σ'`
  have hσ : ‖(σL B) (A.phiHalf B s y m)‖ ≤ exp (expBH B a s y (NumberField.place (σL B))) *
      ((∑ u, ‖(σL B) (A.ιL B (A.p u))‖ * (A.P.qw u)⁻¹) * A.cTerm * Yt) := by
    refine (hA.norm_phiHalf_le B hsS y m).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    exact hY
  have hY0 : 0 < Yt := by
    have h1 : 0 < Y₁ := by rw [hY₁]; have : 0 < ρ - z₀ := by linarith
                           positivity
    have hE0 : 0 ≤ A.errX a s z₀ := by
      have := A.hP.L_nonneg
      unfold errX; rw [abs_of_nonneg hz₀pos.le]; positivity
    have h2 : 0 ≤ Y₂ := by rw [hY₂]; positivity
    have h3 : 0 ≤ Y₃ := by rw [hY₃]; positivity
    rw [hYt]; linarith
  -- `κ ln Y_t < −(n + 0.525)N`
  have hκY : κ * log Yt < -((A.P.n : ℝ) + 0.525) * N := by
    set a' := 2 * exp 1 * exp (-(N * (q + 1 / 2))) with ha'
    set b' := W * exp K₂ * (N * ((T : ℝ) + 1) + 1) with hb'
    have ha'0 : 0 < a' := by rw [ha']; positivity
    have hYab : Yt ≤ a' + b' := by rw [hYt]; linarith
    by_cases hcase : b' ≤ a'
    · have hY2 : Yt ≤ 2 * a' := by linarith
      have hl := log_le_log hY0 hY2
      rw [ha', log_mul (by norm_num) (by positivity), log_mul (by positivity) (exp_pos _).ne',
        log_mul (by norm_num) (exp_pos _).ne', log_exp, log_exp] at hl
      have hl2 : log 2 ≤ 0.7 := by linarith [log_two_lt_d9]
      have h1 : κ * log Yt ≤ κ * (0.7 + (0.7 + 1) + -(N * (q + 1 / 2))) :=
        mul_le_mul_of_nonneg_left (by linarith) hκ0.le
      have e : κ * (0.7 + (0.7 + 1) + -(N * (q + 1 / 2))) =
          2.4 * κ - N * (κ * q) - κ * N / 2 := by ring
      rw [e, hκq] at h1
      have h2 : N ≤ κ * N := le_mul_of_one_le_left hN0.le hκ1
      have h3 : 2 * Bb ≥ 16 * (A.P.D * A.P.G) := by linarith
      have h5 : κ ≤ 2 := hκ2
      linarith
    · push Not at hcase
      have hb'0 : 0 < b' := lt_trans ha'0 hcase
      have hWpos : 0 < W := by
        rw [hb'] at hb'0
        rcases hW0.lt_or_eq with h | h
        · exact h
        · rw [← h] at hb'0; simp at hb'0
      have hY2 : Yt ≤ 2 * b' := by linarith
      have hl := log_le_log hY0 hY2
      have hF0 : 0 < N * ((T : ℝ) + 1) + 1 := by positivity
      rw [hb', log_mul (by norm_num) (by positivity), log_mul (by positivity) hF0.ne',
        log_mul hWpos.ne' (exp_pos _).ne', log_exp] at hl
      have hlW := hlogW hWpos
      have hlF : log (N * ((T : ℝ) + 1) + 1) ≤ log N + A.P.L + 1 := by
        have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
        have hTL : (T : ℝ) ≤ A.P.L := by
          have := hP.T_le s
          refine this.trans ?_
          unfold MData.L
          have h2 : ((2 : ℝ) ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
          have hm : 0 ≤ A.P.mu / A.P.c1 := div_nonneg hP.mu_pos.le hP.c1_pos.le
          calc ((2 : ℝ) ^ s)⁻¹ * A.P.mu / A.P.c1 = ((2 : ℝ) ^ s)⁻¹ * (A.P.mu / A.P.c1) := by ring
            _ ≤ 1 * (A.P.mu / A.P.c1) := mul_le_mul_of_nonneg_right h2 hm
            _ = A.P.mu / A.P.c1 := one_mul _
        have hN1 : 1 ≤ N := by
          rw [hN]; exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hX1) (by linarith)
        have hle : N * ((T : ℝ) + 1) + 1 ≤ N * (A.P.L + 2) := by
          have := mul_le_mul_of_nonneg_left (show (T : ℝ) + 1 ≤ A.P.L + 1 by linarith) hN0.le
          linarith
        have := log_le_log hF0 hle
        rw [log_mul (by linarith) (by linarith)] at this
        have : log (A.P.L + 2) ≤ A.P.L + 1 := (log_le_sub_one_of_pos (by linarith)).trans
          (by linarith)
        linarith
      have hdL : d ≤ A.P.L := by
        rw [hd]
        have h2 : ((2 : ℝ) ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        have h5 : A.P.L / η ≤ A.P.L := div_le_self (by linarith) (by linarith)
        have h0 : 0 ≤ A.P.L / η := by positivity
        have := mul_le_mul_of_nonneg_right h2 h0
        linarith
      have hK₂le : K₂ ≤ 1.195 * N + A.P.L + 1 := by
        rw [hK₂]
        have : 3 * N / (2 * η) ≤ 0.195 * N := by
          rw [div_le_iff₀ (by linarith)]
          have := mul_le_mul_of_nonneg_left hηge hN0.le
          linarith
        linarith
      -- collect
      set S0 := log 2 + (A.P.C0N + (1 + q) + log N + (0.5 + 2 * A.P.D + A.P.L)) +
        (A.P.L + 1) + (log N + A.P.L + 1) with hS0
      have hlY : log Yt ≤ S0 + 1.195 * N + log ‖A.Lam‖ := by rw [hS0]; linarith
      have hS0pos : 0 ≤ S0 := by
        rw [hS0]
        have := Real.log_nonneg hN1g
        have : 0 ≤ q := by rw [hq]; positivity
        have := hP.C0N_pos
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
        linarith
      have h1 : κ * log Yt ≤ κ * S0 + 1.195 * (κ * N) + κ * log ‖A.Lam‖ := by
        have := mul_le_mul_of_nonneg_left hlY hκ0.le
        linarith
      have h2 : κ * S0 ≤ 2 * S0 := mul_le_mul_of_nonneg_right hκ2 hS0pos
      have hS0small : 2 * S0 ≤ 0.05 * Bb := by
        rw [hS0]
        have hl2 : log 2 ≤ 0.7 := by linarith [log_two_lt_d9]
        have hlN : 2 * log N ≤ 0.00408 * Bb + 12 := by linarith
        linarith
      have hbud := budget185 (n := (A.P.n : ℝ)) (κ := κ) hn hκ2
      have h3 : ((A.P.n : ℝ) + 0.525) * N + 1.195 * (κ * N) ≤
          2.04 * Bb * ((A.P.n : ℝ) + 0.525 + 1.195 * κ) := by
        have : ((A.P.n : ℝ) + 0.525) * N + 1.195 * (κ * N) =
            N * ((A.P.n : ℝ) + 0.525 + 1.195 * κ) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hNle (by positivity)
      have h4 : 2.04 * Bb * ((A.P.n : ℝ) + 0.525 + 1.195 * κ) + 0.05 * Bb ≤
          1.14 * (Bb * (2 * (A.P.n : ℝ) + 1 + 2 * κ)) := by
        have hB0 : 0 ≤ Bb := by rw [hBb]; positivity
        have := mul_le_mul_of_nonneg_left hbud hB0
        linarith
      linarith
  -- conclude with the generic zero test
  have hκL := A.kapSigma_le B
  rw [hκ] at hκL
  have hlYneg : log Yt < 0 := by
    have hN' : 0 ≤ ((A.P.n : ℝ) + 0.525) * N := by positivity
    by_contra hc; push Not at hc
    have : 0 ≤ κ * log Yt := mul_nonneg hκ0.le hc
    linarith
  have hmM0 : ∑ j, m j ≤ A.P.M0 := by
    have := MData.Mnu_le_M0 hP (s + 1) 0
    omega
  refine zero_test_gen (A.phiHalf B s y m) (A.kHalf s (2 * y + 1) m) (A.deltaH B s y)
    (fun u ↦ A.ιL B (A.p u)) rfl A.P.qw (fun u ↦ exp_pos _) A.cTerm_pos
    (fun u ↦ hA.kHalf_le hsS (hP.polyOK_half (by omega)) y hzρ m hmM0 u)
    (expBH B a s y) (hA.finNA_expBH B s y) (hA.abv_deltaH_le B s y) hpL (σL B) hY0 hσ
    (hA.placeSum_expBH_le B s y) hLpL ?_
  have hκL' : κ * log Yt ≥
      (by classical exact ((archAbsVal (K := B.halfField)).count
        (NumberField.place (σL B)) : ℝ)) * log Yt := by
    exact mul_le_mul_of_nonpos_right hκL hlYneg.le
  rw [← hDL]
  linarith

end AuxSetup

end Matveev
