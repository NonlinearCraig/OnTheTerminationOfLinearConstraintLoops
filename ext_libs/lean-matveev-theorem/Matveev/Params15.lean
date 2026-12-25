module

public import Matveev.Params
public import Matveev.Lemma142

/-!
# The numerics of [M] §15

Blueprint M6c3b. The estimates of [M] §15 that only involve the parameters (`MData`). The
objects themselves (the system (9.9), Lemmas 15.1–15.2) are M6c3c. Write
`W = BN·1.5D ln(eD)`, so that `γ₀ = C₀ξω·W` (15.3) and `W₀ = 1 + ln W`.

* `W ≥ 7`, from (6.2) (`Wq_ge`). This makes the bound on `γ₀` work; see below.
* `NL/A_j ≥ 600` for `A_j ≤ Ωξ₀(n−1)D ln(e^{n+3}D)` (`NL_ge`; [M]: `> 2.8·10⁴`).
* **`M₀ + ‖x‖ + ‖y‖ ≤ γ₀`** (`gam0_bound`), given the coordinate bounds
  `|x_j| ≤ ½L(1 + B)` and `|y_j| ≤ BNL·1.5D ln(eD)(1 + 1/600)` of §15.
* **(15.4)**: `e^{1.04H} ≤ γ₀/C₀ξω` (`exp_H_le`) and
  `(1.1/√(2πμ))(eγ₀/μ)^μ ≤ 0.01e^G` for `μ = C₀ξω` (`eq154`). Indeed `(eγ₀/μ)^μ = e^{μW₀} = e^G`.
* `H/e ≤ 0.4ε₁G` (`H_div_e_le`), for `Σ δ(l₀, m₀, 0) ≤ 1.6e^{H/e}` in Lemma 15.1.
* `M₀ + n ≤ (1 + nε₁)C₀ξω` (`M0_add_n_le`), `2X₀ + 1 ≤ 4c₁DW₀ + 3` (`two_X0_add_one_le`),
  `1 + 3/(4c₁DW₀) ≤ 1 + 1.5ε₂`.
* **The ratio `ln Π/(J ln q) ≤ 1`** in Lemma 15.2 (`pi_ratio_le`), from (12.1b) and `γ ≥ 1`.
* **(15.7)** in the weaker form `J ≤ e^{(2n−1)ε₁G}` (`J_le`; [M]: `e^{(n−0.5)ε₁G}`).

Departures from [M].
* (15.8) as transcribed, `I ≤ 4c₁DW₀(1 + ¼ε₂)(…)`, fails when `c₁DW₀ε₂` is near its minimum
  `½`: in fact `2X₀ + 1 ≤ 4c₁DW₀ + 3`, and `3 ≤ ε₂c₁DW₀` need not hold. The ratio of Lemma 15.2
  only needs `1 + 3/(4c₁DW₀) ≤ 1 + 1.5ε₂`, and then (12.1b) still gives `≤ 1`.
* (15.7): [M]'s chain `J ≤ e^{(n−0.6)C₀}e^{0.1ε₁G}` has margin only `0.9` at `n = 2`, `κ = 2`.
  Lemmas 15.1 and 15.2 use `J` only through `√J` in exponents with coefficients
  `(c/2) + 0.4 ≤ n` and `(c/2) + 0.3 ≤ n`, so `c = 2n − 1` suffices, with a wide margin.
-/

@[expose] public section

open Real

namespace Matveev

namespace MData

variable (P : MData)

/-- `W = BN·1.5D ln(eD)`; then `γ₀ = C₀ξω·W` and `W₀ = 1 + ln W`. -/
noncomputable def Wq : ℝ := P.B * P.N * 1.5 * P.D * log (exp 1 * P.D)

/-- `γ₀ = C₀ξωBN·1.5D ln(eD)` (15.3). -/
noncomputable def gam0 : ℝ := P.mu * P.Wq

/-- `X = (½nη)^{−κ}(N/Ω)Lⁿ`, the size of `𝓛₀` in (10.4). -/
noncomputable def Xc : ℝ := ((P.n : ℝ) / 2 * P.eta)⁻¹ ^ P.κ * (P.N * P.L ^ P.n / P.Ω)

variable {P}

lemma Valid.Wq_ge_B (hP : P.Valid) : 1.5 * P.B ≤ P.Wq := by
  have hL := hP.logeD
  have hN := hP.N_ge
  have hD := hP.hD
  have hB := hP.hB
  have h1 : (1 : ℝ) ≤ P.N * P.D * log (exp 1 * P.D) := by
    have := one_le_mul_of_one_le_of_one_le hN hD
    exact one_le_mul_of_one_le_of_one_le this hL
  have e : P.Wq = 1.5 * P.B * (P.N * P.D * log (exp 1 * P.D)) := by unfold Wq; ring
  rw [e]; nlinarith

lemma Valid.Wq_pos (hP : P.Valid) : 0 < P.Wq := by
  have := hP.Wq_ge_B; have := hP.hB; linarith

/-- `W₀ = 1 + ln W`. -/
lemma Valid.W0N_eq_log (hP : P.Valid) : P.W0N = 1 + log P.Wq := by
  have e : 1.5 * exp 1 * P.B * P.N * P.D * log (exp 1 * P.D) = exp 1 * P.Wq := by
    unfold Wq; ring
  rw [W0N, e, log_mul (exp_pos 1).ne' hP.Wq_pos.ne', log_exp]

/-- `G = C₀ξω · W₀`. -/
lemma G_eq_mu_mul : P.G = P.mu * P.W0N := by unfold G mu; ring

/-- `n ξ₀(n − 1) ≤ C(n)`. -/
lemma n_xi0_pred_le_Cn (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    (n : ℝ) * xi0 (n - 1) κ ≤ Cn n κ := by
  have h1 := xi0_le (n - 1) κ hκ
  have h2 := Cn_ge_pow n κ (by omega) hκ
  have hn2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h3 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h4 : (12.4 : ℝ) ^ (n - 1) ≤ 29.55 ^ (n - 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h5 : (2 : ℝ) ^ (n - 1) * 6.2 ^ (n - 1) = 12.4 ^ (n - 1) := by
    rw [← mul_pow]; norm_num
  have hx0 : 0 ≤ xi0 (n - 1) κ := (xi0_pos _ _ hκ).le
  calc (n : ℝ) * xi0 (n - 1) κ ≤ 2 ^ n * (2 * 6.2 ^ (n - 1)) := by
        gcongr
    _ = 4 * 12.4 ^ (n - 1) := by rw [h3, ← h5]; ring
    _ ≤ 50000 * 29.55 ^ (n - 1) := by
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 12.4 by norm_num) (n - 1)]
    _ ≤ Cn n κ := h2

/-- `B ≥ 1.98 C₀ D ≥ 31`, from (6.2). -/
lemma Valid.B_ge (hP : P.Valid) : 31 ≤ P.B := by
  have h62 := hP.h62
  have hC := n_xi0_pred_le_Cn P.n P.κ hP.hn hP.hκ
  have hn := hP.n_ge
  have hx : 0 < xi0 (P.n - 1) P.κ := xi0_pos _ _ hP.hκ
  have hnx : 0 < (P.n : ℝ) * xi0 (P.n - 1) P.κ := by positivity
  have hC0 := hP.C0_ge
  have hD := hP.hD
  have hlD := hP.logD
  have hq : 1 ≤ Cn P.n P.κ / (P.n * xi0 (P.n - 1) P.κ) := by rw [le_div_iff₀ hnx]; linarith
  have e : 1.98 * Cn P.n P.κ * C0 P.n P.D * P.D / (P.n * xi0 (P.n - 1) P.κ) =
      1.98 * C0 P.n P.D * P.D * (Cn P.n P.κ / (P.n * xi0 (P.n - 1) P.κ)) := by ring
  rw [e] at h62
  have hC0' : 15.8 ≤ C0 P.n P.D := by linarith
  have : 31 ≤ 1.98 * C0 P.n P.D * P.D := by nlinarith
  nlinarith

/-- `W = BN·1.5D ln(eD) ≥ 7`, from (6.2). -/
lemma Valid.Wq_ge (hP : P.Valid) : 7 ≤ P.Wq := by
  have := hP.Wq_ge_B; have := hP.B_ge; linarith

/-- `C₀ξω ≥ 1/ε₁ ≥ 10⁴`. -/
lemma Valid.mu_ge (hP : P.Valid) : 10000 ≤ P.mu := by
  have h1 := hP.one_le_e1_C0N
  have he := eps1_le_1e4 P.n P.κ hP.hn hP.hκ
  have e : P.e1 * P.xi * P.om * P.C0N = P.e1 * P.mu := by unfold mu; ring
  rw [e] at h1
  have := hP.mu_pos
  unfold e1 at h1
  nlinarith

/-- `ε₁G ≥ C₀` and `ε₁G ≥ W₀`. -/
lemma Valid.C0N_le_e1G (hP : P.Valid) : P.C0N ≤ P.e1 * P.G := by
  have h := hP.one_le_e1_W0N
  have e : P.e1 * P.G = (P.e1 * P.xi * P.om * P.W0N) * P.C0N := by unfold G; ring
  rw [e]; nlinarith [hP.C0N_pos]

lemma Valid.W0N_le_e1G (hP : P.Valid) : P.W0N ≤ P.e1 * P.G := by
  have h := hP.one_le_e1_C0N
  have e : P.e1 * P.G = (P.e1 * P.xi * P.om * P.C0N) * P.W0N := by unfold G; ring
  rw [e]; nlinarith [hP.W0N_pos]

/-- `NL/A_j ≥ 600` for `A_j ≤ Ωξ₀(n − 1)D ln(e^{n+3}D)` ([M] §12: `> 2.8·10⁴`). -/
theorem Valid.NL_ge (hP : P.Valid) {a : ℝ}
    (ha : a ≤ P.Ω * xi0 (P.n - 1) P.κ * P.D * log (exp ((P.n : ℝ) + 3) * P.D)) :
    600 * a ≤ P.N * P.L := by
  have hD0 : 0 < P.D := by linarith [hP.hD]
  rw [log_mul (exp_pos _).ne' hD0.ne', log_exp] at ha
  have hn := hP.n_ge
  have hl := hP.logD
  have hN0 : (0 : ℝ) < P.N := by linarith [hP.N_ge]
  have hΩ := hP.hΩ
  have hpred := xi0_pred_le P.n P.κ hP.hn hP.hκ
  have hd := eps1_decay P.n P.κ hP.hn hP.hκ
  have he0 := eps0_le P.n P.κ hP.hn hP.hκ
  have hx := hP.xi_pos
  have he1x := hP.e1_mul_xi
  have hg := hP.one_le_gam
  have hC := hP.C0_ge
  have hCN := hP.C0_le
  -- `NL = C₀ξγDΩ/c₁`
  have hNL : P.N * P.L = P.C0N * P.xi * P.gam * P.D * P.Ω / P.c1 := by
    unfold L mu om; field_simp
  rw [hNL, le_div_iff₀ hP.c1_pos]
  -- `ξ₀(n − 1) ≤ 2ε₁ξ · 10/31`
  have h0 : xi0 (P.n - 1) P.κ ≤ 2 * P.e1 * P.xi * (10 / 31) := by
    have : 2 * P.e1 * P.xi = xi0 P.n P.κ := by rw [mul_assoc, he1x]; ring
    rw [this]; linarith
  -- `(n + 1)ε₁ ≤ 0.0012`
  have h1 : ((P.n : ℝ) + 1) * P.e1 ≤ 0.0012 := by
    have h10 : (10 : ℝ) ≤ P.n * (P.n + 3) := by nlinarith
    have hp : 0 ≤ ((P.n : ℝ) + 1) * P.e1 := by have := hP.e1_pos; positivity
    unfold e1 at hp ⊢
    nlinarith
  have he10 := hP.e1_pos
  have hc1 : P.c1 ≤ 2.001 * ((P.n : ℝ) + 1) := by unfold c1 e0; nlinarith
  have hCg : (P.n : ℝ) + 3 + log P.D ≤ P.C0N * P.gam := by nlinarith
  have hA : 0 ≤ P.Ω * P.D := by positivity
  have ha0 : a ≤ P.Ω * P.D * (P.n + 3 + log P.D) * (2 * P.e1 * P.xi * (10 / 31)) := by
    calc a ≤ P.Ω * xi0 (P.n - 1) P.κ * P.D * (P.n + 3 + log P.D) := ha
      _ = P.Ω * P.D * (P.n + 3 + log P.D) * xi0 (P.n - 1) P.κ := by ring
      _ ≤ _ := by gcongr
  have hc1n : 600 * P.c1 * (2 * P.e1 * (10 / 31)) ≤ 1 := by
    have k : P.c1 * P.e1 ≤ 2.001 * ((P.n : ℝ) + 1) * P.e1 :=
      mul_le_mul_of_nonneg_right hc1 he10.le
    have e : 600 * P.c1 * (2 * P.e1 * (10 / 31)) = (12000 / 31) * (P.c1 * P.e1) := by ring
    rw [e]
    nlinarith
  have hq : 0 ≤ P.Ω * P.D * (P.n + 3 + log P.D) * P.xi := by positivity
  calc 600 * a * P.c1 ≤ 600 * (P.Ω * P.D * (P.n + 3 + log P.D) *
        (2 * P.e1 * P.xi * (10 / 31))) * P.c1 := by
        have := hP.c1_pos; gcongr
    _ = (P.Ω * P.D * (P.n + 3 + log P.D) * P.xi) * (600 * P.c1 * (2 * P.e1 * (10 / 31))) := by
        ring
    _ ≤ (P.Ω * P.D * (P.n + 3 + log P.D) * P.xi) * 1 := mul_le_mul_of_nonneg_left hc1n hq
    _ ≤ (P.Ω * P.D * (P.C0N * P.gam) * P.xi) := by
        rw [mul_one]; gcongr
    _ = P.C0N * P.xi * P.gam * P.D * P.Ω := by ring

/-- **[M] §15: `M₀ + ‖x‖ + ‖y‖ ≤ γ₀`**, for `(n − 1)` coordinates with `|x_j| ≤ ½L(1 + B)` and
`|y_j| ≤ BNL·1.5D ln(eD)(1 + 1/600)`. It uses `W ≥ 7`, that is (6.2). -/
theorem Valid.gam0_bound (hP : P.Valid) :
    (P.M0 : ℝ) + ((P.n : ℝ) - 1) * (P.L * (1 + P.B) / 2) +
        ((P.n : ℝ) - 1) * (P.Wq * P.L * (1 + 1 / 600)) ≤ P.gam0 := by
  have hW := hP.Wq_ge
  have hWB := hP.Wq_ge_B
  have hmu := hP.mu_pos
  have hn := hP.n_ge
  have hM0 : (P.M0 : ℝ) ≤ P.mu := Nat.floor_le hmu.le
  have hc1 : 2 * ((P.n : ℝ) + 1) ≤ P.c1 := by
    have := hP.e0_pos; unfold c1; nlinarith
  -- `(n − 1)L ≤ μ/2`
  have hL : ((P.n : ℝ) - 1) * P.L ≤ P.mu / 2 := by
    unfold L
    rw [← mul_div_assoc, div_le_iff₀ hP.c1_pos]
    nlinarith
  have hL0 : 0 ≤ ((P.n : ℝ) - 1) * P.L := by
    have : 0 ≤ P.L := by unfold L; exact div_nonneg hmu.le hP.c1_pos.le
    have : (0 : ℝ) ≤ P.n - 1 := by linarith
    positivity
  have hB : (1 + P.B) / 2 ≤ P.Wq * (2 / 3) := by have := hP.hB; linarith
  have hB0 : 0 ≤ (1 + P.B) / 2 + P.Wq * (1 + 1 / 600) := by
    have := hP.hB; have := hP.Wq_pos; positivity
  have hS : (1 + P.B) / 2 + P.Wq * (1 + 1 / 600) ≤ P.Wq * (2 / 3) + P.Wq * (1 + 1 / 600) := by
    linarith
  calc (P.M0 : ℝ) + ((P.n : ℝ) - 1) * (P.L * (1 + P.B) / 2) +
        ((P.n : ℝ) - 1) * (P.Wq * P.L * (1 + 1 / 600))
      = P.M0 + (((P.n : ℝ) - 1) * P.L) * ((1 + P.B) / 2 + P.Wq * (1 + 1 / 600)) := by ring
    _ ≤ P.mu + (P.mu / 2) * (P.Wq * (2 / 3) + P.Wq * (1 + 1 / 600)) := by
        refine add_le_add hM0 (mul_le_mul hL hS hB0 (by positivity))
    _ ≤ P.mu * P.Wq := by nlinarith
    _ = P.gam0 := rfl

/-- `exp(1.04H) ≤ W = γ₀/μ`, so `d₀(m₀) ≤ e^{1.04H(μ−M)} ≤ (γ₀/μ)^{μ−M}` ((15.4)). -/
lemma Valid.exp_H_le (hP : P.Valid) : exp (1.04 * P.H) ≤ P.Wq := by
  have hW := hP.Wq_ge
  have e : 1.5 * P.B * P.N * P.D * log (exp 1 * P.D) = P.Wq := by unfold Wq; ring
  have hH : (P.H : ℝ) ≤ 0.96 * log P.Wq := by
    unfold H; rw [e]
    exact Nat.floor_le (by have := log_nonneg (show (1 : ℝ) ≤ P.Wq by linarith); positivity)
  have hl := log_nonneg (show (1 : ℝ) ≤ P.Wq by linarith)
  calc exp (1.04 * P.H) ≤ exp (log P.Wq) := exp_le_exp.mpr (by nlinarith)
    _ = P.Wq := exp_log (by linarith)

/-- `H/e ≤ 0.4ε₁G`, for `Σ_{l₀} δ(l₀, m₀, 0) ≤ 1.6e^{H/e} ≤ 1.6e^{0.4ε₁G}` (Lemma 15.1). -/
lemma Valid.H_div_e_le (hP : P.Valid) : P.H / exp 1 ≤ 0.4 * (P.e1 * P.G) := by
  have hW := hP.Wq_ge
  have e : 1.5 * P.B * P.N * P.D * log (exp 1 * P.D) = P.Wq := by unfold Wq; ring
  have hl := log_nonneg (show (1 : ℝ) ≤ P.Wq by linarith)
  have hH : (P.H : ℝ) ≤ 0.96 * log P.Wq := by
    unfold H; rw [e]; exact Nat.floor_le (by positivity)
  have hW0 := hP.W0N_eq_log
  have hG := hP.W0N_le_e1G
  have he := exp_one_gt_d9
  rw [div_le_iff₀ (exp_pos 1)]
  nlinarith

/-- **(15.4)**, right-hand side: `(1.1/√(2πμ))(eγ₀/μ)^μ ≤ 0.01e^G` for `μ = C₀ξω`. -/
theorem Valid.eq154 (hP : P.Valid) :
    1.1 / √(2 * π * P.mu) * (exp 1 * P.gam0 / P.mu) ^ P.mu ≤ 0.01 * exp P.G := by
  have hmu := hP.mu_ge
  have hmu0 := hP.mu_pos
  have e1 : exp 1 * P.gam0 / P.mu = exp P.W0N := by
    rw [hP.W0N_eq_log, exp_add, exp_log hP.Wq_pos]; unfold gam0; field_simp
  have e2 : exp P.W0N ^ P.mu = exp P.G := by
    rw [← exp_mul, G_eq_mu_mul]; ring_nf
  rw [e1, e2]
  have hs : 250 ≤ √(2 * π * P.mu) := by
    rw [le_sqrt (by norm_num) (by positivity)]
    have := pi_gt_d2
    nlinarith
  have : 1.1 / √(2 * π * P.mu) ≤ 0.01 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have := exp_pos P.G
  nlinarith

/-- `M₀ + n ≤ (1 + nε₁)C₀ξω` (since `ε₁C₀ξω ≥ 1`). -/
lemma Valid.M0_add_n_le (hP : P.Valid) : (P.M0 : ℝ) + P.n ≤ (1 + P.n * P.e1) * P.mu := by
  have hM0 : (P.M0 : ℝ) ≤ P.mu := Nat.floor_le hP.mu_pos.le
  have h1 := hP.one_le_e1_C0N
  have e : P.e1 * P.xi * P.om * P.C0N = P.e1 * P.mu := by unfold mu; ring
  rw [e] at h1
  have hn : (0 : ℝ) ≤ P.n := Nat.cast_nonneg _
  nlinarith

/-- `2X₀ + 1 ≤ 4c₁DW₀ + 3` (the factor `2X₀ + 1` of `I` in (15.8)). -/
lemma Valid.two_X0_add_one_le (hP : P.Valid) :
    2 * (P.X 0 : ℝ) + 1 ≤ 4 * P.c1 * P.D * P.W0N + 3 := by
  have h := hP.X_mul_le 0
  have ht := lt_T_add_one (P := P) 0
  simp only [pow_zero, inv_one, one_mul] at ht
  have hT : (0 : ℝ) < P.T 0 + 1 := by positivity
  have hc := hP.c1_pos
  have hmu := hP.mu_pos
  -- `X₀ ≤ 2DG/(T₀ + 1) + 1 ≤ 2DGc₁/μ + 1 = 2c₁DW₀ + 1`
  have hX : (P.X 0 : ℝ) ≤ 2 * P.D * P.G / ((P.T 0 : ℝ) + 1) + 1 := by
    rw [div_add_one hT.ne', le_div_iff₀ hT]; linarith
  have hG : 2 * P.D * P.G / ((P.T 0 : ℝ) + 1) ≤ 2 * P.c1 * P.D * P.W0N := by
    rw [div_le_iff₀ hT]
    have hDG : 0 ≤ 2 * P.D * P.G := by have := hP.G_pos; have := hP.hD; positivity
    have e : 2 * P.c1 * P.D * P.W0N * ((P.T 0 : ℝ) + 1) =
        2 * P.D * P.G * (P.c1 * ((P.T 0 : ℝ) + 1) / P.mu) := by
      rw [G_eq_mu_mul]; field_simp
    rw [e]
    have : 1 ≤ P.c1 * ((P.T 0 : ℝ) + 1) / P.mu := by
      rw [le_div_iff₀ hmu, one_mul]
      rw [div_lt_iff₀ hc] at ht; linarith
    nlinarith
  linarith

/-- `1 + 3/(4c₁DW₀) ≤ 1 + 1.5ε₂` (from `2c₁W₀ε₂ ≥ 1`). -/
lemma Valid.three_div_le (hP : P.Valid) : 3 / (4 * P.c1 * P.D * P.W0N) ≤ 1.5 * P.e2 := by
  have h := hP.one_le_c1_W0N_e2
  have hc := hP.c1_pos
  have hW := hP.W0N_pos
  have hD := hP.hD
  have he := hP.e2_pos
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **The ratio of Lemma 15.2**: `ln Π/(J ln q)` is at most
`(1 + ε₀)^{n+1}(1 + 1.5ε₂)(n + 2 + 1.5nε₂ + nε₁)(1 + nε₁)ⁿ / ((n + 2.1)γ(1 − ε₁))`, and this is
`≤ 1` by (12.1b) and `γ ≥ 1`. -/
theorem Valid.pi_ratio_le (hP : P.Valid) :
    (1 + P.e0) ^ (P.n + 1) * (1 + 1.5 * P.e2) * (P.n + 2 + 1.5 * P.n * P.e2 + P.n * P.e1) *
        (1 + P.n * P.e1) ^ P.n ≤ ((P.n : ℝ) + 2.1) * P.gam * (1 - P.e1) := by
  have h121 := eq121b P.n P.κ hP.hn hP.hκ
  have hg := hP.one_le_gam
  have he0 := hP.e0_pos
  have he1 := hP.e1_pos
  have he2 := hP.e2_pos
  have he1s := eps1_le_1e4 P.n P.κ hP.hn hP.hκ
  have hn := hP.n_ge
  unfold e0 e1 e2 at *
  set a := eps0 P.n P.κ
  set b := eps1 P.n P.κ
  set c := eps2 P.n
  -- `1 ≤ (1 + nε₁)(1 − ε₁)`
  have hb : 1 ≤ (1 + P.n * b) * (1 - b) := by
    have h1 : P.n * b ≤ (P.n : ℝ) - 1 := by nlinarith
    have : 0 ≤ b * ((P.n : ℝ) - 1 - P.n * b) := mul_nonneg he1.le (by linarith)
    nlinarith
  have hQ0 : 0 ≤ (1 + a) ^ (P.n + 1) := by positivity
  have hR0 : 0 ≤ (1 + P.n * b) ^ P.n := by positivity
  have key : (1 + a) ^ (P.n + 1) * (1 + 1.5 * c) * (P.n + 2 + 1.5 * P.n * c + P.n * b) *
      (1 + P.n * b) ^ P.n * ((1 + P.n * b) * (1 - b)) ≤
        (1 + 2 * c) * ((1 + a) * (1 + P.n * b)) ^ (P.n + 1) *
          ((P.n : ℝ) + 2 + 2 * P.n * c + 3 * P.n * b) * (1 - b) := by
    rw [mul_pow, pow_succ (1 + P.n * b) P.n]
    have h1 : (1 + 1.5 * c) ≤ 1 + 2 * c := by linarith
    have h2 : ((P.n : ℝ) + 2 + 1.5 * P.n * c + P.n * b) ≤ P.n + 2 + 2 * P.n * c + 3 * P.n * b := by
      nlinarith
    have h3 : (0 : ℝ) ≤ 1 - b := by linarith
    have : (1 + a) ^ (P.n + 1) * (1 + 1.5 * c) * (P.n + 2 + 1.5 * P.n * c + P.n * b) *
        (1 + P.n * b) ^ P.n * ((1 + P.n * b) * (1 - b)) =
        ((1 + a) ^ (P.n + 1) * ((1 + P.n * b) ^ P.n * (1 + P.n * b))) *
          ((1 + 1.5 * c) * (P.n + 2 + 1.5 * P.n * c + P.n * b)) * (1 - b) := by ring
    rw [this]
    have : (1 + 2 * c) * ((1 + a) ^ (P.n + 1) * ((1 + P.n * b) ^ P.n * (1 + P.n * b))) *
        ((P.n : ℝ) + 2 + 2 * P.n * c + 3 * P.n * b) * (1 - b) =
        ((1 + a) ^ (P.n + 1) * ((1 + P.n * b) ^ P.n * (1 + P.n * b))) *
          ((1 + 2 * c) * (P.n + 2 + 2 * P.n * c + 3 * P.n * b)) * (1 - b) := by ring
    rw [this]
    gcongr
  have hL0 : 0 ≤ (1 + a) ^ (P.n + 1) * (1 + 1.5 * c) * (P.n + 2 + 1.5 * P.n * c + P.n * b) *
      (1 + P.n * b) ^ P.n := by positivity
  calc (1 + a) ^ (P.n + 1) * (1 + 1.5 * c) * (P.n + 2 + 1.5 * P.n * c + P.n * b) *
        (1 + P.n * b) ^ P.n
      ≤ (1 + a) ^ (P.n + 1) * (1 + 1.5 * c) * (P.n + 2 + 1.5 * P.n * c + P.n * b) *
        (1 + P.n * b) ^ P.n * ((1 + P.n * b) * (1 - b)) := le_mul_of_one_le_right hL0 hb
    _ ≤ (1 + 2 * c) * ((1 + a) * (1 + P.n * b)) ^ (P.n + 1) *
          ((P.n : ℝ) + 2 + 2 * P.n * c + 3 * P.n * b) * (1 - b) := key
    _ ≤ ((P.n : ℝ) + 2.1) * (1 - b) := by
        have h3 : (0 : ℝ) ≤ 1 - b := by linarith
        exact mul_le_mul_of_nonneg_right h121.le h3
    _ ≤ ((P.n : ℝ) + 2.1) * P.gam * (1 - b) := by
        have h3 : (0 : ℝ) ≤ 1 - b := by linarith
        have : ((P.n : ℝ) + 2.1) ≤ ((P.n : ℝ) + 2.1) * P.gam :=
          le_mul_of_one_le_right (by linarith) hg
        exact mul_le_mul_of_nonneg_right this h3

end MData

/-- `Z(n) = (8/n!)(n + 2.1)(2(n + 1))^{n+1} = ξ(½nη)^{−κ}`. -/
noncomputable def Zf (n : ℕ) : ℝ :=
  8 / (n.factorial : ℝ) * ((n : ℝ) + 2.1) * (2 * ((n : ℝ) + 1)) ^ (n + 1)

lemma xiCore_eq_Zf (n : ℕ) : xiCore n = Zf n * exp n := rfl

lemma xiP_eq_Zf (n κ : ℕ) : xiP n κ = Zf n * ((n : ℝ) / 2 * etaP n κ) ^ κ := rfl

lemma Zf_pos (n : ℕ) : 0 < Zf n := by unfold Zf; positivity

/-- `(1 + 1/(n + 1))^{n+1} ≤ e`. -/
lemma pow_succ_div_le_exp (n : ℕ) : (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 1) ≤ exp 1 := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h : ((n : ℝ) + 2) / ((n : ℝ) + 1) ≤ exp (1 / ((n : ℝ) + 1)) := by
    have := add_one_le_exp (1 / ((n : ℝ) + 1))
    have e : ((n : ℝ) + 2) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + 1 := by field_simp; ring
    rw [e]; exact this
  calc (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 1) ≤ exp (1 / ((n : ℝ) + 1)) ^ (n + 1) :=
        pow_le_pow_left₀ (by positivity) h _
    _ = exp 1 := by rw [← exp_natCast_mul]; congr 1; push_cast; field_simp

/-- `Z(n + 1) ≤ 2e² Z(n)` for `n ≥ 1`. -/
lemma Zf_succ_le (n : ℕ) (hn : 1 ≤ n) : Zf (n + 1) ≤ 2 * exp 1 ^ 2 * Zf n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfac0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  set q : ℝ := ((n : ℝ) + 2) / ((n : ℝ) + 1) with hq
  have hq1 := pow_succ_div_le_exp n
  rw [← hq] at hq1
  have hq0 : 0 < q := by positivity
  set X : ℝ := (2 * ((n : ℝ) + 1)) ^ (n + 1) with hX
  have hX0 : 0 ≤ X := by positivity
  have e1 : Zf (n + 1) =
      8 / (n.factorial : ℝ) * ((n : ℝ) + 3.1) * (2 * X) * (q * q ^ (n + 1)) := by
    have h4 : (2 * (((n + 1 : ℕ) : ℝ) + 1)) ^ (n + 1 + 1) =
        2 * ((n : ℝ) + 1) * X * q ^ (n + 2) := by
      push_cast; rw [hX, hq, div_pow, mul_pow, mul_pow]; field_simp; ring
    rw [Zf, h4, Nat.factorial_succ, pow_succ' q (n + 1)]
    push_cast
    field_simp
    ring
  -- `(n + 3.1) q ≤ e(n + 2.1)`
  have hk : ((n : ℝ) + 3.1) * q ≤ exp 1 * ((n : ℝ) + 2.1) := by
    have he := exp_one_gt_d9
    rw [hq, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have k : 2.7182818283 * (((n : ℝ) + 2.1) * ((n : ℝ) + 1)) ≤
        exp 1 * (((n : ℝ) + 2.1) * ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right he.le (by positivity)
    nlinarith
  rw [e1, Zf]
  have hP0 : 0 ≤ 8 / (n.factorial : ℝ) * (2 * X) := by positivity
  calc 8 / (n.factorial : ℝ) * ((n : ℝ) + 3.1) * (2 * X) * (q * q ^ (n + 1))
      = (8 / (n.factorial : ℝ) * (2 * X)) * ((((n : ℝ) + 3.1) * q) * q ^ (n + 1)) := by ring
    _ ≤ (8 / (n.factorial : ℝ) * (2 * X)) * ((exp 1 * ((n : ℝ) + 2.1)) * exp 1) := by
        gcongr
    _ = 2 * exp 1 ^ 2 * (8 / (n.factorial : ℝ) * ((n : ℝ) + 2.1) * X) := by ring

/-- `Z(n) ≤ 8(2e²)^{n+1}` for `n ≥ 1`. -/
lemma Zf_le (n : ℕ) (hn : 1 ≤ n) : Zf n ≤ 8 * (2 * exp 1 ^ 2) ^ (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := exp_one_sq_gt
    have h1 : (7.389 : ℝ) ^ 2 ≤ (exp 1 ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) h.le 2
    simp only [Zf, Nat.factorial_one, Nat.cast_one]
    nlinarith
  | succ k hk ih =>
    calc Zf (k + 1) ≤ 2 * exp 1 ^ 2 * Zf k := Zf_succ_le k hk
      _ ≤ 2 * exp 1 ^ 2 * (8 * (2 * exp 1 ^ 2) ^ (k + 1)) := by gcongr
      _ = 8 * (2 * exp 1 ^ 2) ^ (k + 1 + 1) := by ring

lemma two_le_exp_07 : (2 : ℝ) ≤ exp 0.7 := by
  have := log_two_lt_d9
  calc (2 : ℝ) = exp (log 2) := (exp_log (by norm_num)).symm
    _ ≤ exp 0.7 := exp_le_exp.mpr (by linarith)

lemma exp_11_le : exp 1.1 ≤ 3.1 := by
  have h := exp_bound_div_one_sub_of_interval (x := 0.1) (by norm_num) (by norm_num)
  have e : exp 1.1 = exp 1 * exp 0.1 := by rw [← exp_add]; norm_num
  rw [e]
  have := exp_one_lt_d9
  have h0 : 0 < exp 0.1 := exp_pos _
  have : exp 1 * exp 0.1 ≤ 2.7182818286 * (1 / (1 - 0.1)) := by
    have := exp_pos 1
    gcongr
  linarith [show (2.7182818286 : ℝ) * (1 / (1 - 0.1)) ≤ 3.1 by norm_num]

lemma two_exp_sq_le_exp27 : 2 * exp 1 ^ 2 ≤ exp 2.7 := by
  have e : exp 2.7 = exp 0.7 * exp 1 ^ 2 := by rw [← exp_natCast_mul, ← exp_add]; norm_num
  rw [e]; have := two_le_exp_07; have := exp_pos 1; gcongr

/-- `1/ε₁ ≤ 8e^{2.6n + 5.23}` for `n ≥ 2`. -/
lemma inv_eps1_le (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    (eps1 n κ)⁻¹ ≤ 8 * exp (2.6 * n + 5.23) := by
  have hc := xiCore_pos n
  have h2κ : (2 : ℝ) ^ κ / κ = 2 := by rcases hκ with rfl | rfl <;> norm_num
  have hE : exp ((κ : ℝ) + 0.53) ≤ exp 2.53 :=
    exp_le_exp.mpr (by rcases hκ with rfl | rfl <;> norm_num)
  have h31 : (0 : ℝ) < 3.1 ^ n := by positivity
  have hinv : (eps1 n κ)⁻¹ ≤ xiCore n * exp 2.53 / 3.1 ^ n := by
    rw [eps1_eq n κ hn (by rcases hκ with rfl | rfl <;> norm_num), h2κ]
    rw [inv_div, le_div_iff₀ h31]
    have e : 2 * xiCore n * exp ((κ : ℝ) + 0.53) / (3.1 ^ n * 2) * 3.1 ^ n =
        xiCore n * exp ((κ : ℝ) + 0.53) := by field_simp
    rw [e]; gcongr
  have hZ := Zf_le n (by omega)
  have hpow : (2 * exp 1 ^ 2) ^ (n + 1) ≤ exp (2.7 * ((n : ℝ) + 1)) := by
    calc (2 * exp 1 ^ 2) ^ (n + 1) ≤ exp 2.7 ^ (n + 1) :=
          pow_le_pow_left₀ (by positivity) two_exp_sq_le_exp27 _
      _ = exp (2.7 * ((n : ℝ) + 1)) := by rw [← exp_natCast_mul]; push_cast; ring_nf
  have h31' : exp (1.1 * n) ≤ 3.1 ^ n := by
    calc exp (1.1 * n) = exp 1.1 ^ n := by rw [← exp_natCast_mul]; ring_nf
      _ ≤ 3.1 ^ n := pow_le_pow_left₀ (exp_pos _).le exp_11_le n
  calc (eps1 n κ)⁻¹ ≤ xiCore n * exp 2.53 / 3.1 ^ n := hinv
    _ = Zf n * exp n * exp 2.53 / 3.1 ^ n := by rw [xiCore_eq_Zf]
    _ ≤ 8 * exp (2.7 * ((n : ℝ) + 1)) * exp n * exp 2.53 / exp (1.1 * n) := by
        gcongr
        calc Zf n ≤ 8 * (2 * exp 1 ^ 2) ^ (n + 1) := hZ
          _ ≤ 8 * exp (2.7 * ((n : ℝ) + 1)) := by gcongr
    _ = 8 * exp (2.6 * n + 5.23) := by
        rw [mul_assoc 8, mul_assoc 8, mul_div_assoc, ← exp_add, ← exp_add, ← exp_sub]
        congr 2; ring

/-- `log y ≤ y/4 + 0.39`. -/
lemma log_le_quarter {y : ℝ} (hy : 0 < y) : log y ≤ y / 4 + 0.39 := by
  have h := log_le_sub_one_of_pos (show 0 < y / 4 by positivity)
  have e : log y = log 4 + log (y / 4) := by
    rw [← log_mul (by norm_num) (by positivity)]; congr 1; ring
  have h4 : log (4 : ℝ) < 1.39 := by
    have e4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [e4, log_pow]; have := log_two_lt_d9; push_cast; linarith
  linarith

lemma le_exp_of_log {a b : ℝ} (ha : 0 < a) (h : log a ≤ b) : a ≤ exp b := by
  rw [← exp_log ha]; exact exp_le_exp.mpr h

lemma eight_le_exp : (8 : ℝ) ≤ exp 2.08 := by
  refine le_exp_of_log (by norm_num) ?_
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; have := log_two_lt_d9; push_cast; linarith

lemma sixteen_le_exp : (16 : ℝ) ≤ exp 2.78 := by
  refine le_exp_of_log (by norm_num) ?_
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; have := log_two_lt_d9; push_cast; linarith

namespace MData

variable {P : MData}

set_option maxHeartbeats 1000000 in -- a long chain of explicit estimates
/-- **(15.7)**, weak form: `J = (L₀ + 1)|𝓛₀| ≤ e^{(2n−1)ε₁G}` whenever `|𝓛₀| ≤ X + 1`
(see the module docstring for why `2n − 1` suffices). -/
theorem Valid.J_le (hP : P.Valid) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ P.Xc + 1) :
    ((P.L0 : ℝ) + 1) * c ≤ exp ((2 * P.n - 1) * (P.e1 * P.G)) := by
  set y := P.e1 * P.G with hydef
  have hn := hP.n_ge
  have hlN := hP.logN
  have hlD := hP.logD
  have hD := hP.hD
  have hN := hP.N_ge
  have he1 := hP.e1_pos
  have hx := hP.xi_pos
  have hom := hP.om_pos
  have hW0 := hP.W0N_pos
  have hC0 := hP.C0N_pos
  have hc1 := hP.c1_pos
  have hΩ := hP.hΩ
  -- `y ≥ C₀ ≥ 4.4n + 7 + ln N + ln D`
  have hyC : 4.4 * (P.n : ℝ) + 7 + log P.N + log P.D ≤ y := by
    have := hP.C0N_le_e1G; have := hP.C0N_eq; have := hP.C0_ge; linarith
  have hy0 : 0 < y := by linarith
  -- `W₀ξω ≥ 1`, `W₀ ≥ 1`, `C₀ ≥ 1`
  have hV : 1 ≤ P.W0N * P.xi * P.om := by
    have h := hP.one_le_e1_W0N
    have he := eps1_le_1e4 P.n P.κ hP.hn hP.hκ
    have hp : 0 < P.W0N * P.xi * P.om := by positivity
    have e : P.e1 * P.xi * P.om * P.W0N = P.e1 * (P.W0N * P.xi * P.om) := by ring
    rw [e] at h
    unfold e1 at h
    nlinarith
  have hW1 : 1 ≤ P.W0N := by have := hP.W0_le; have := hP.W0_ge; linarith
  have hC1 : 1 ≤ P.C0N := by have := hP.C0_le; have := hP.C0_ge; linarith
  have hL0 : (P.L0 : ℝ) + 1 ≤ 2 * (P.W0N * P.xi * P.om) := by
    have : (P.L0 : ℝ) ≤ P.W0N * P.xi * P.om := Nat.floor_le (by positivity)
    linarith
  -- `y = ε₁C₀(W₀ξω)` and `LW₀ = y/(ε₁c₁)`
  have hyE : y = P.e1 * P.C0N * (P.W0N * P.xi * P.om) := by rw [hydef]; unfold G; ring
  have hLW : P.L * P.W0N = y / (P.e1 * P.c1) := by
    rw [hyE]; unfold L mu; field_simp
  -- `ξ(½nη)^{−κ} = Z(n)` and `ωN/Ω = γD`
  have hn0 : (0 : ℝ) < P.n := by linarith
  have hη0 : 0 < (P.n : ℝ) / 2 * P.eta := by
    have := etaP_pos P.n P.κ; unfold eta; positivity
  have hZ : P.xi * ((P.n : ℝ) / 2 * P.eta)⁻¹ ^ P.κ = Zf P.n := by
    change xiP P.n P.κ * ((P.n : ℝ) / 2 * etaP P.n P.κ)⁻¹ ^ P.κ = Zf P.n
    have hp := (pow_pos hη0 P.κ).ne'
    unfold eta at hp
    rw [xiP_eq_Zf, inv_pow, mul_assoc, mul_inv_cancel₀ hp, mul_one]
  have hγ : P.om * P.N / P.Ω = P.gam * P.D := by
    have : (P.N : ℝ) ≠ 0 := by linarith
    unfold om; field_simp
  -- the main term: `W₀ξωX ≤ Z γD (y/(ε₁c₁))ⁿ`
  have hT1 : P.W0N * P.xi * P.om * P.Xc ≤
      Zf P.n * (P.gam * P.D) * (y / (P.e1 * P.c1)) ^ P.n := by
    have hWn : P.W0N ≤ P.W0N ^ P.n := by
      calc P.W0N = P.W0N ^ 1 := (pow_one _).symm
        _ ≤ P.W0N ^ P.n := pow_le_pow_right₀ hW1 (by have := hP.hn; omega)
    have hLp : 0 ≤ P.L := by unfold L; exact div_nonneg hP.mu_pos.le hc1.le
    have hX0 : 0 ≤ P.xi * P.om * P.Xc := by unfold Xc; positivity
    calc P.W0N * P.xi * P.om * P.Xc = P.W0N * (P.xi * P.om * P.Xc) := by ring
      _ ≤ P.W0N ^ P.n * (P.xi * P.om * P.Xc) := mul_le_mul_of_nonneg_right hWn hX0
      _ = (P.xi * ((P.n : ℝ) / 2 * P.eta)⁻¹ ^ P.κ) * (P.om * P.N / P.Ω) *
            (P.L * P.W0N) ^ P.n := by unfold Xc; rw [mul_pow]; field_simp
      _ = Zf P.n * (P.gam * P.D) * (y / (P.e1 * P.c1)) ^ P.n := by rw [hZ, hγ, hLW]
  -- the second term: `W₀ξω ≤ y/ε₁`
  have hT2 : P.W0N * P.xi * P.om ≤ y * (P.e1)⁻¹ := by
    rw [hyE]
    have : 0 ≤ P.W0N * P.xi * P.om := by positivity
    calc P.W0N * P.xi * P.om ≤ P.C0N * (P.W0N * P.xi * P.om) := le_mul_of_one_le_left this hC1
      _ = P.e1 * P.C0N * (P.W0N * P.xi * P.om) * (P.e1)⁻¹ := by field_simp
  -- numerical bounds
  have hie : (P.e1)⁻¹ ≤ 8 * exp (2.6 * P.n + 5.23) := inv_eps1_le P.n P.κ hP.hn hP.hκ
  have hc1' : 6 ≤ P.c1 := by have := hP.e0_pos; unfold c1; nlinarith
  have hq : y / (P.e1 * P.c1) ≤ exp (0.3 + 2.6 * P.n + 5.23 + log y) := by
    have h43 : (4 / 3 : ℝ) ≤ exp 0.3 := by
      have := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.3 by norm_num)
      norm_num at this ⊢; linarith
    have k3 : 0 < exp (2.6 * (P.n : ℝ) + 5.23) := exp_pos _
    have hd : y / (P.e1 * P.c1) ≤ y * ((4 / 3) * exp (2.6 * P.n + 5.23)) := by
      rw [div_le_iff₀ (by positivity)]
      have k2 : P.e1 * (P.e1)⁻¹ = 1 := mul_inv_cancel₀ he1.ne'
      have k4 : 1 ≤ P.e1 * (8 * exp (2.6 * P.n + 5.23)) := by
        calc (1 : ℝ) = P.e1 * (P.e1)⁻¹ := k2.symm
          _ ≤ P.e1 * (8 * exp (2.6 * P.n + 5.23)) := mul_le_mul_of_nonneg_left hie he1.le
      have k5 : y ≤ y * (P.e1 * (8 * exp (2.6 * P.n + 5.23))) := le_mul_of_one_le_right hy0.le k4
      have k6 : y * (P.e1 * (8 * exp (2.6 * P.n + 5.23))) ≤
          y * ((4 / 3) * exp (2.6 * P.n + 5.23)) * (P.e1 * P.c1) := by
        have : y * (P.e1 * (8 * exp (2.6 * P.n + 5.23))) =
            y * ((4 / 3) * exp (2.6 * P.n + 5.23)) * (P.e1 * 6) := by ring
        rw [this]
        have : 0 ≤ y * ((4 / 3) * exp (2.6 * P.n + 5.23)) * P.e1 := by positivity
        nlinarith
      linarith
    calc y / (P.e1 * P.c1) ≤ y * ((4 / 3) * exp (2.6 * P.n + 5.23)) := hd
      _ ≤ y * (exp 0.3 * exp (2.6 * P.n + 5.23)) := by gcongr
      _ = exp 0.3 * exp (2.6 * P.n + 5.23) * y := by ring
      _ = exp (0.3 + 2.6 * P.n + 5.23 + log y) := by
          rw [exp_add (0.3 + 2.6 * P.n + 5.23), exp_log hy0,
            show (0.3 : ℝ) + 2.6 * P.n + 5.23 = 0.3 + (2.6 * P.n + 5.23) by ring,
            exp_add 0.3 (2.6 * (P.n : ℝ) + 5.23)]
  have hly := log_le_quarter hy0
  have hqn : (y / (P.e1 * P.c1)) ^ P.n ≤ exp (P.n * (2.6 * P.n + 5.92 + y / 4)) := by
    calc (y / (P.e1 * P.c1)) ^ P.n ≤ exp (0.3 + 2.6 * P.n + 5.23 + log y) ^ P.n :=
          pow_le_pow_left₀ (by positivity) hq _
      _ = exp (P.n * (0.3 + 2.6 * P.n + 5.23 + log y)) := by rw [← exp_natCast_mul]
      _ ≤ exp (P.n * (2.6 * P.n + 5.92 + y / 4)) := by
          apply exp_le_exp.mpr; nlinarith
  have hZn : Zf P.n ≤ exp (2.08 + 2.7 * ((P.n : ℝ) + 1)) := by
    calc Zf P.n ≤ 8 * (2 * exp 1 ^ 2) ^ (P.n + 1) := Zf_le P.n (by have := hP.hn; omega)
      _ ≤ exp 2.08 * exp 2.7 ^ (P.n + 1) := by
          gcongr
          · exact eight_le_exp
          · exact two_exp_sq_le_exp27
      _ = exp (2.08 + 2.7 * ((P.n : ℝ) + 1)) := by
          rw [← exp_natCast_mul, ← exp_add]; push_cast; ring_nf
  have hgD : P.gam * P.D ≤ exp (log P.N + log P.D) := by
    rw [exp_add, exp_log (by linarith), exp_log (by linarith)]
    have := hP.gam_le; gcongr
  have h2 : (2 : ℝ) ≤ exp 0.7 := two_le_exp_07
  have h16 := sixteen_le_exp
  set E := (2 * (P.n : ℝ) - 1) * y with hE
  -- polynomial inequalities
  have hP1 : 2.78 + (2.08 + 2.7 * ((P.n : ℝ) + 1) + (log P.N + log P.D) +
      P.n * (2.6 * P.n + 5.92 + y / 4)) + 0.7 ≤ E := by
    have k1 : 0 ≤ (1.75 * (P.n : ℝ) - 1) * (y - (4.4 * P.n + 7 + log P.N + log P.D)) :=
      mul_nonneg (by linarith) (by linarith)
    have k2 : 0 ≤ (1.75 * (P.n : ℝ) - 2) * (log P.N + log P.D) :=
      mul_nonneg (by linarith) (by linarith)
    rw [hE]; nlinarith
  have hP2 : 2.78 + log y + (2.6 * P.n + 5.23) + 0.7 ≤ E := by
    have k1 : 0 ≤ ((P.n : ℝ) - 2) * y := mul_nonneg (by linarith) hy0.le
    rw [hE]; nlinarith
  -- assemble
  have hA : 2 * (Zf P.n * (P.gam * P.D) * (y / (P.e1 * P.c1)) ^ P.n) ≤ exp E / 2 := by
    have hg0 : 0 ≤ P.gam * P.D := by have := hP.one_le_gam; positivity
    have hm : Zf P.n * (P.gam * P.D) * (y / (P.e1 * P.c1)) ^ P.n ≤
        exp (2.08 + 2.7 * ((P.n : ℝ) + 1)) * exp (log P.N + log P.D) *
          exp (P.n * (2.6 * P.n + 5.92 + y / 4)) := by
      have := (Zf_pos P.n).le
      gcongr
    rw [← exp_add, ← exp_add] at hm
    set F := 2.08 + 2.7 * ((P.n : ℝ) + 1) + (log P.N + log P.D) +
      P.n * (2.6 * P.n + 5.92 + y / 4) with hF
    have hx : exp (2.78 + F + 0.7) ≤ exp E := exp_le_exp.mpr hP1
    rw [exp_add, exp_add] at hx
    have hF0 := exp_pos F
    have k1 : 16 * exp F ≤ exp 2.78 * exp F := mul_le_mul_of_nonneg_right h16 hF0.le
    have k2 : exp 2.78 * exp F * 2 ≤ exp 2.78 * exp F * exp 0.7 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hB : 2 * (y * (P.e1)⁻¹) ≤ exp E / 2 := by
    have k : y * (P.e1)⁻¹ ≤ y * (8 * exp (2.6 * P.n + 5.23)) :=
      mul_le_mul_of_nonneg_left hie hy0.le
    have hx : exp (2.78 + log y + (2.6 * P.n + 5.23) + 0.7) ≤ exp E := exp_le_exp.mpr hP2
    rw [exp_add, exp_add, exp_add, exp_log hy0] at hx
    set Q := exp (2.6 * (P.n : ℝ) + 5.23) with hQ
    have hQ0 : 0 < Q := exp_pos _
    have k1 : 16 * (y * Q) ≤ exp 2.78 * (y * Q) := mul_le_mul_of_nonneg_right h16 (by positivity)
    have k2 : exp 2.78 * y * Q * 2 ≤ exp 2.78 * y * Q * exp 0.7 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have e1 : y * (8 * Q) = 8 * (y * Q) := by ring
    have e2 : exp 2.78 * (y * Q) = exp 2.78 * y * Q := by ring
    linarith
  calc ((P.L0 : ℝ) + 1) * c ≤ (2 * (P.W0N * P.xi * P.om)) * (P.Xc + 1) := by
        have : 0 ≤ (P.L0 : ℝ) + 1 := by positivity
        exact mul_le_mul hL0 hc hc0 (by positivity)
    _ = 2 * (P.W0N * P.xi * P.om * P.Xc) + 2 * (P.W0N * P.xi * P.om) := by ring
    _ ≤ 2 * (Zf P.n * (P.gam * P.D) * (y / (P.e1 * P.c1)) ^ P.n) + 2 * (y * (P.e1)⁻¹) := by
        gcongr
    _ ≤ exp E / 2 + exp E / 2 := add_le_add hA hB
    _ = exp E := by ring

end MData

end Matveev
