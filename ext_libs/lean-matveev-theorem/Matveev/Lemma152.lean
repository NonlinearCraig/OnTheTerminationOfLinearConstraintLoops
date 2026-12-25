module

public import Matveev.Params15
public import Matveev.Cited.MatveevSiegel

/-!
# [M] Lemma 15.2: the initial auxiliary function

Blueprint M6c3c1. Lemma 15.2 says that the system (9.9) for `s = 0` has a solution
`p ∈ K^J ∖ 0` with `‖p‖_𝒬 ≤ e^{nε₁G}`. Here it is proved for an abstract system with the shape of
(9.9), from the bound (15.5) on its coefficient vectors (Lemma 15.1, M6c3c3).

This file: the numerical core. With `I = (2X₀ + 1)|Mi|` equations and `J = (L₀ + 1)c`
unknowns, where `c ≥ X` and `|Mi| ≤ ((1 + nε₁)C₀ξω)ⁿ/n!`, we have

`|Mi|(Ln/D)X₀(X₀ + 1) + I(2 + nε₁)G ≤ J · C₀L₀/2`        (`lemma152_numeric`).

The left side bounds `ln Π`, the logarithm of the product in (13.1). The right side is `J ln q`,
since `q = e^{C₀L₀/2}` (15.2). The proof is [M]'s:
* `X₀(X₀ + 1)/(2X₀ + 1) ≤ (X₀ + ½)/2` and `2X₀ + 1 ≤ 4c₁DW₀ + 3` give
  `ln Π ≤ IG(n + 2 + 1.5nε₂ + nε₁)`;
* `I ≤ 4c₁DW₀(1 + 1.5ε₂)((1 + nε₁)C₀ξω)ⁿ/n!` and `J ≥ W₀ξω X`, `L₀ ≥ (1 − ε₁)W₀ξω`;
* after cancelling, the ratio is the one of `pi_ratio_le`, which is `≤ 1` by (12.1b).
-/

@[expose] public section

open Real Finset

namespace Matveev

/-- `Σ_{|x| ≤ X} |x| = X(X + 1)`. -/
lemma sum_abs_Icc (X : ℕ) : ∑ x ∈ Icc (-(X : ℤ)) X, (|x| : ℤ) = X * (X + 1) := by
  induction X with
  | zero => simp
  | succ k ih =>
    have e : Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
        insert (-((k : ℤ) + 1)) (insert ((k : ℤ) + 1) (Icc (-(k : ℤ)) k)) := by
      ext x; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [e, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih]
    push_cast
    rw [abs_of_neg (by omega), abs_of_pos (by omega)]
    ring

namespace MData

variable {P : MData}

/-- `W₀ξω · X = W₀ Z(n) γD Lⁿ`. -/
lemma Valid.W0_xi_om_Xc (hP : P.Valid) :
    P.W0N * P.xi * P.om * P.Xc = P.W0N * Zf P.n * (P.gam * P.D) * P.L ^ P.n := by
  have hn0 : (0 : ℝ) < P.n := by linarith [hP.n_ge]
  have hη0 : 0 < (P.n : ℝ) / 2 * P.eta := by
    have := etaP_pos P.n P.κ; unfold eta; positivity
  have hZ : P.xi * ((P.n : ℝ) / 2 * P.eta)⁻¹ ^ P.κ = Zf P.n := by
    change xiP P.n P.κ * ((P.n : ℝ) / 2 * etaP P.n P.κ)⁻¹ ^ P.κ = Zf P.n
    have hp := (pow_pos hη0 P.κ).ne'
    unfold eta at hp
    rw [xiP_eq_Zf, inv_pow, mul_assoc, mul_inv_cancel₀ hp, mul_one]
  have hγ : P.om * P.N / P.Ω = P.gam * P.D := by
    have : (P.N : ℝ) ≠ 0 := by linarith [hP.N_ge]
    have := hP.hΩ.ne'
    unfold om; field_simp
  calc P.W0N * P.xi * P.om * P.Xc
      = P.W0N * (P.xi * ((P.n : ℝ) / 2 * P.eta)⁻¹ ^ P.κ) * (P.om * P.N / P.Ω) * P.L ^ P.n := by
        unfold Xc; ring
    _ = _ := by rw [hZ, hγ]

/-- The numerical core of **[M] Lemma 15.2**: `ln Π ≤ J ln q` (see the module docstring). -/
theorem Valid.lemma152_numeric (hP : P.Valid) {Bm c : ℝ} (hBm0 : 0 ≤ Bm)
    (hBm : Bm ≤ ((1 + P.n * P.e1) * P.mu) ^ P.n / P.n.factorial) (hc : P.Xc ≤ c) :
    Bm * (P.L * P.n / P.D) * ((P.X 0 : ℝ) * (P.X 0 + 1)) +
        (2 * (P.X 0 : ℝ) + 1) * Bm * ((2 + P.n * P.e1) * P.G) ≤
      ((P.L0 : ℝ) + 1) * c * (P.C0N * P.L0 / 2) := by
  have hn := hP.n_ge
  have hD := hP.hD
  have hD0 : 0 < P.D := by linarith
  have hc1 := hP.c1_pos
  have hmu := hP.mu_pos
  have hG := hP.G_pos
  have hW0 := hP.W0N_pos
  have hC0 := hP.C0N_pos
  have he1 := hP.e1_pos
  have he2 := hP.e2_pos
  have hx := hP.xi_pos
  have hom := hP.om_pos
  have hLp : 0 < P.L := by unfold L; positivity
  set X0 : ℝ := (P.X 0 : ℝ) with hX0
  have hX00 : 0 ≤ X0 := Nat.cast_nonneg _
  set Y : ℝ := P.n + 2 + 1.5 * P.n * P.e2 + P.n * P.e1 with hY
  -- Step 1: `(Ln/D) X₀(X₀+1) ≤ (2X₀+1) · nG(1 + 1.5ε₂)`
  have h2X := hP.two_X0_add_one_le
  have h3 := hP.three_div_le
  have hGμ : P.G = P.mu * P.W0N := G_eq_mu_mul
  have hS1 : (P.L * P.n / P.D) * (X0 * (X0 + 1)) ≤
      (2 * X0 + 1) * (P.n * P.G * (1 + 1.5 * P.e2)) := by
    have hq : X0 * (X0 + 1) ≤ (2 * X0 + 1) * ((X0 + 1 / 2) / 2) := by nlinarith
    have hX : X0 + 1 / 2 ≤ 2 * P.c1 * P.D * P.W0N + 1.5 := by linarith
    have hk : (P.L * P.n / P.D) * ((2 * P.c1 * P.D * P.W0N + 1.5) / 2) ≤
        P.n * P.G * (1 + 1.5 * P.e2) := by
      have e : (P.L * P.n / P.D) * ((2 * P.c1 * P.D * P.W0N + 1.5) / 2) =
          P.n * P.G * (1 + 3 / (4 * P.c1 * P.D * P.W0N)) := by
        rw [hGμ]; unfold L; field_simp; ring
      rw [e]
      have : (0 : ℝ) ≤ P.n * P.G := by positivity
      gcongr
    have hLn : 0 ≤ P.L * P.n / P.D := by positivity
    calc (P.L * P.n / P.D) * (X0 * (X0 + 1)) ≤
          (P.L * P.n / P.D) * ((2 * X0 + 1) * ((X0 + 1 / 2) / 2)) :=
          mul_le_mul_of_nonneg_left hq hLn
      _ = (2 * X0 + 1) * ((P.L * P.n / P.D) * ((X0 + 1 / 2) / 2)) := by ring
      _ ≤ (2 * X0 + 1) * ((P.L * P.n / P.D) * ((2 * P.c1 * P.D * P.W0N + 1.5) / 2)) := by
          gcongr
      _ ≤ (2 * X0 + 1) * (P.n * P.G * (1 + 1.5 * P.e2)) := by gcongr
  -- so the left side is at most `I G Y`
  have hL1 : Bm * (P.L * P.n / P.D) * (X0 * (X0 + 1)) + (2 * X0 + 1) * Bm * ((2 + P.n * P.e1) * P.G)
      ≤ (2 * X0 + 1) * Bm * (P.G * Y) := by
    have : Bm * ((P.L * P.n / P.D) * (X0 * (X0 + 1))) ≤
        Bm * ((2 * X0 + 1) * (P.n * P.G * (1 + 1.5 * P.e2))) := mul_le_mul_of_nonneg_left hS1 hBm0
    have e1 : Bm * (P.L * P.n / P.D) * (X0 * (X0 + 1)) =
        Bm * ((P.L * P.n / P.D) * (X0 * (X0 + 1))) := by ring
    have e2 : (2 * X0 + 1) * Bm * (P.G * Y) = Bm * ((2 * X0 + 1) * (P.n * P.G * (1 + 1.5 * P.e2)))
        + (2 * X0 + 1) * Bm * ((2 + P.n * P.e1) * P.G) := by rw [hY]; ring
    linarith
  -- Step 2: `I ≤ 4c₁DW₀(1 + 1.5ε₂) · ((1 + nε₁)μ)ⁿ/n!`
  have hI : (2 * X0 + 1) * Bm ≤
      4 * P.c1 * P.D * P.W0N * (1 + 1.5 * P.e2) *
        (((1 + P.n * P.e1) * P.mu) ^ P.n / P.n.factorial) := by
    have h2X' : 2 * X0 + 1 ≤ 4 * P.c1 * P.D * P.W0N * (1 + 1.5 * P.e2) := by
      have e : 4 * P.c1 * P.D * P.W0N * (1 + 1.5 * P.e2) =
          4 * P.c1 * P.D * P.W0N + 4 * P.c1 * P.D * P.W0N * (1.5 * P.e2) := by ring
      have : 3 ≤ 4 * P.c1 * P.D * P.W0N * (1.5 * P.e2) := by
        rw [div_le_iff₀ (by positivity)] at h3; linarith
      linarith
    exact mul_le_mul h2X' hBm hBm0 (by positivity)
  -- Step 3: `J C₀L₀/2 ≥ W₀ Z γD Lⁿ · G(1 − ε₁)/2`
  have hV : 1 ≤ P.e1 * (P.W0N * P.xi * P.om) := by
    have h := hP.one_le_e1_W0N
    calc (1 : ℝ) ≤ P.e1 * P.xi * P.om * P.W0N := h
      _ = P.e1 * (P.W0N * P.xi * P.om) := by ring
  have hL0lo : (1 - P.e1) * (P.W0N * P.xi * P.om) ≤ P.L0 := by
    have := Nat.lt_floor_add_one (P.W0N * P.xi * P.om)
    unfold L0; nlinarith
  have hL0hi : P.W0N * P.xi * P.om ≤ (P.L0 : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (P.W0N * P.xi * P.om); unfold L0; linarith
  have hXc0 : 0 ≤ P.Xc := by
    unfold Xc
    have hη : 0 ≤ ((P.n : ℝ) / 2 * P.eta)⁻¹ := by
      have := etaP_pos P.n P.κ; unfold eta; positivity
    exact mul_nonneg (pow_nonneg hη _)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hLp.le _)) hP.hΩ.le)
  have hc0 : 0 ≤ c := hXc0.trans hc
  have he1s := eps1_le_1e4 P.n P.κ hP.hn hP.hκ
  have he1' : P.e1 ≤ 0.0001 := he1s
  have hJ : P.W0N * Zf P.n * (P.gam * P.D) * P.L ^ P.n * (P.G * (1 - P.e1) / 2) ≤
      ((P.L0 : ℝ) + 1) * c * (P.C0N * P.L0 / 2) := by
    rw [← hP.W0_xi_om_Xc]
    have hCL : P.G * (1 - P.e1) / 2 ≤ P.C0N * P.L0 / 2 := by
      have : P.G * (1 - P.e1) = P.C0N * ((1 - P.e1) * (P.W0N * P.xi * P.om)) := by
        unfold G; ring
      rw [this]; gcongr
    have hg0 : 0 ≤ P.G * (1 - P.e1) / 2 := by
      have : 0 ≤ 1 - P.e1 := by linarith
      positivity
    exact mul_le_mul (mul_le_mul hL0hi hc hXc0 (by positivity)) hCL hg0
      (mul_nonneg (by positivity) hc0)
  -- Step 4: compare, via `pi_ratio_le`
  have hR := hP.pi_ratio_le
  have hZ0 := Zf_pos P.n
  have hfac0 : (0 : ℝ) < P.n.factorial := by exact_mod_cast Nat.factorial_pos _
  have hc1pow : 8 * P.c1 ^ (P.n + 1) / P.n.factorial =
      Zf P.n * (1 + P.e0) ^ (P.n + 1) / ((P.n : ℝ) + 2.1) := by
    unfold Zf c1; rw [mul_pow, mul_pow]; field_simp
  set Afac : ℝ := P.W0N * P.D * P.mu ^ P.n * P.G / (2 * P.c1 ^ P.n) with hAfac
  have hA0 : 0 < Afac := by positivity
  have hlhs : 4 * P.c1 * P.D * P.W0N * (1 + 1.5 * P.e2) *
      (((1 + P.n * P.e1) * P.mu) ^ P.n / P.n.factorial) * (P.G * Y) =
      Afac * (8 * P.c1 ^ (P.n + 1) / P.n.factorial *
        ((1 + 1.5 * P.e2) * (1 + P.n * P.e1) ^ P.n * Y)) := by
    rw [hAfac, mul_pow]; field_simp; ring
  have hrhs : P.W0N * Zf P.n * (P.gam * P.D) * P.L ^ P.n * (P.G * (1 - P.e1) / 2) =
      Afac * (Zf P.n * P.gam * (1 - P.e1)) := by
    rw [hAfac]; unfold L; rw [div_pow]; field_simp
  have hbr : 8 * P.c1 ^ (P.n + 1) / P.n.factorial * ((1 + 1.5 * P.e2) * (1 + P.n * P.e1) ^ P.n * Y)
      ≤ Zf P.n * P.gam * (1 - P.e1) := by
    rw [hc1pow]
    have hn21 : (0 : ℝ) < (P.n : ℝ) + 2.1 := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hn21]
    have e : Zf P.n * (1 + P.e0) ^ (P.n + 1) * ((1 + 1.5 * P.e2) * (1 + P.n * P.e1) ^ P.n * Y) =
        Zf P.n * ((1 + P.e0) ^ (P.n + 1) * (1 + 1.5 * P.e2) *
          (P.n + 2 + 1.5 * P.n * P.e2 + P.n * P.e1) * (1 + P.n * P.e1) ^ P.n) := by
      rw [hY]; ring
    rw [e]
    calc Zf P.n * ((1 + P.e0) ^ (P.n + 1) * (1 + 1.5 * P.e2) *
          (P.n + 2 + 1.5 * P.n * P.e2 + P.n * P.e1) * (1 + P.n * P.e1) ^ P.n)
        ≤ Zf P.n * (((P.n : ℝ) + 2.1) * P.gam * (1 - P.e1)) := mul_le_mul_of_nonneg_left hR hZ0.le
      _ = Zf P.n * P.gam * (1 - P.e1) * ((P.n : ℝ) + 2.1) := by ring
  have hGY : 0 ≤ P.G * Y := by
    have : (0 : ℝ) ≤ Y := by rw [hY]; positivity
    positivity
  calc Bm * (P.L * P.n / P.D) * ((P.X 0 : ℝ) * (P.X 0 + 1)) +
        (2 * (P.X 0 : ℝ) + 1) * Bm * ((2 + P.n * P.e1) * P.G)
      ≤ (2 * X0 + 1) * Bm * (P.G * Y) := hL1
    _ ≤ 4 * P.c1 * P.D * P.W0N * (1 + 1.5 * P.e2) *
          (((1 + P.n * P.e1) * P.mu) ^ P.n / P.n.factorial) * (P.G * Y) :=
        mul_le_mul_of_nonneg_right hI hGY
    _ = Afac * (8 * P.c1 ^ (P.n + 1) / P.n.factorial *
          ((1 + 1.5 * P.e2) * (1 + P.n * P.e1) ^ P.n * Y)) := hlhs
    _ ≤ Afac * (Zf P.n * P.gam * (1 - P.e1)) := mul_le_mul_of_nonneg_left hbr hA0.le
    _ = P.W0N * Zf P.n * (P.gam * P.D) * P.L ^ P.n * (P.G * (1 - P.e1) / 2) := hrhs.symm
    _ ≤ _ := hJ

end MData

/-- `Σ_{l₀ ≤ L} (L − l₀) = L(L + 1)/2`. -/
lemma sum_fin_sub (L : ℕ) : ∑ i : Fin (L + 1), ((L : ℝ) - (i : ℕ)) = L * (L + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (L : ℝ) - i) (L + 1), sum_sub_distrib, sum_const,
    card_range, nsmul_eq_mul]
  have h := sum_range_id_mul_two (L + 1)
  have h' : (∑ i ∈ range (L + 1), (i : ℝ)) * 2 = (L + 1) * L := by
    have := congrArg (fun k : ℕ ↦ (k : ℝ)) h
    push_cast at this
    simpa using this
  push_cast
  linarith

namespace MData

variable {P : MData}

/-- The weights (15.1): `q(l₀, l) = e^{C₀(L₀−l₀)}` at the archimedean places. -/
noncomputable def qw (P : MData) {T : Type*} (u : Fin (P.L0 + 1) × T) : ℝ :=
  exp (P.C0N * ((P.L0 : ℝ) - (u.1 : ℕ)))

set_option maxHeartbeats 1000000 in -- a long assembly of explicit estimates
/-- **[M] Lemma 15.2** (for an abstract system of the shape (9.9), `s = 0`). The unknowns are
`Fin (L₀ + 1) × T` with `X ≤ |T| ≤ X + 1`, the weights are (15.1), and the equations are
indexed by `𝒳₀ × Mi` with `|Mi| ≤ ((1 + nε₁)C₀ξω)ⁿ/n!`. If the coefficient vectors satisfy
(15.5), `‖a_{x,m}‖_{𝒬'} ≤ 0.02 exp((1/D)Ln|x| + 2G + nε₁G)`, then there is a nonzero solution
with `‖p‖_𝒬 ≤ e^{nε₁G}`. The discriminant enters through `DiscBound K α` (Lemma 14.2). -/
theorem Valid.lemma152 (hP : P.Valid) {K : Type*} [Field K] [NumberField K] {ι : Type*}
    [Fintype ι] (α : ι → K) (hdisc : DiscBound K α)
    (hD : P.D = Module.finrank ℚ K) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hα : ∀ j, Height.logHeight₁ (α j) ≤ a₀)
    (ha₀B : a₀ ≤ P.Ω * xi0 (P.n - 1) P.κ * P.D * log (exp ((P.n : ℝ) + 3) * P.D))
    {T Mi : Type*} [Fintype T] [Fintype Mi]
    (hT : P.Xc ≤ Fintype.card T) (hT' : (Fintype.card T : ℝ) ≤ P.Xc + 1)
    (hMi : (Fintype.card Mi : ℝ) ≤ ((1 + P.n * P.e1) * P.mu) ^ P.n / P.n.factorial)
    (a : {x // x ∈ P.Xset 0 0} × Mi → Fin (P.L0 + 1) × T → K)
    (ha : ∀ e, wLen (P.qw) (a e) ^ (1 / P.D) ≤
      0.02 * exp (P.L * P.n * |((e.1 : ℤ) : ℝ)| / P.D + 2 * P.G + P.n * P.e1 * P.G)) :
    ∃ p : Fin (P.L0 + 1) × T → K, p ≠ 0 ∧ (∀ e, ∑ u, a e u * p u = 0) ∧
      wLen (fun u ↦ (P.qw u)⁻¹) p ^ (1 / P.D) ≤ exp (P.n * P.e1 * P.G) := by
  classical
  have hn := hP.n_ge
  have hG := hP.G_pos
  have he1 := hP.e1_pos
  have hD0 : 0 < P.D := by linarith [hP.hD]
  set y := P.e1 * P.G with hy
  have hy0 : 0 < y := by positivity
  -- sizes
  have hX0card : (Fintype.card {x // x ∈ P.Xset 0 0} : ℝ) = 2 * P.X 0 + 1 := by
    rw [Fintype.card_coe, card_Xset]; simp
  set Bm : ℝ := (Fintype.card Mi : ℝ) with hBm
  set cT : ℝ := (Fintype.card T : ℝ) with hcT
  have hI : (Fintype.card ({x // x ∈ P.Xset 0 0} × Mi) : ℝ) = (2 * P.X 0 + 1) * Bm := by
    rw [Fintype.card_prod]; push_cast; rw [hX0card]
  have hJ : (Fintype.card (Fin (P.L0 + 1) × T) : ℝ) = ((P.L0 : ℝ) + 1) * cT := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hnum := hP.lemma152_numeric (Nat.cast_nonneg _) hMi hT
  -- `Σ_e |x_e| = |Mi| X₀(X₀ + 1)`
  have hsumx : ∑ e : {x // x ∈ P.Xset 0 0} × Mi, |((e.1 : ℤ) : ℝ)| =
      Bm * ((P.X 0 : ℝ) * (P.X 0 + 1)) := by
    have h00 : P.Xset 0 0 = Icc (-(P.X 0 : ℤ)) (P.X 0) := by simp [Xset]
    have hs : ∑ x : {x // x ∈ P.Xset 0 0}, |((x : ℤ) : ℝ)| = (P.X 0 : ℝ) * (P.X 0 + 1) := by
      rw [sum_coe_sort (P.Xset 0 0) (fun x : ℤ ↦ |(x : ℝ)|), h00]
      have h2 := congrArg (fun k : ℤ ↦ (k : ℝ)) (sum_abs_Icc (P.X 0))
      push_cast at h2
      exact h2
    calc ∑ e : {x // x ∈ P.Xset 0 0} × Mi, |((e.1 : ℤ) : ℝ)|
        = ∑ x : {x // x ∈ P.Xset 0 0}, ∑ _m : Mi, |((x : ℤ) : ℝ)| :=
          Fintype.sum_prod_type _
      _ = ∑ x : {x // x ∈ P.Xset 0 0}, Bm * |((x : ℤ) : ℝ)| := by
          simp [sum_const, nsmul_eq_mul, hBm]
      _ = Bm * ((P.X 0 : ℝ) * (P.X 0 + 1)) := by rw [← mul_sum, hs]
  -- positivity facts
  have hL0 : 0 ≤ (P.L0 : ℝ) := Nat.cast_nonneg _
  have hXc0 : 0 < P.Xc := by
    unfold Xc
    have hη : 0 < ((P.n : ℝ) / 2 * P.eta)⁻¹ := by
      have := etaP_pos P.n P.κ; unfold eta; positivity
    have hLp : 0 < P.L := by unfold L; exact div_pos hP.mu_pos hP.c1_pos
    have hN0 : (0 : ℝ) < P.N := by linarith [hP.N_ge]
    exact mul_pos (pow_pos hη _) (div_pos (mul_pos hN0 (pow_pos hLp _)) hP.hΩ)
  have hcT0 : 0 < cT := lt_of_lt_of_le hXc0 hT
  have hJ0 : 0 < (Fintype.card (Fin (P.L0 + 1) × T) : ℝ) := by rw [hJ]; positivity
  have hC0L0 : P.C0N * P.L0 ≤ P.G := by
    have : (P.L0 : ℝ) ≤ P.W0N * P.xi * P.om :=
      Nat.floor_le (by have := hP.W0N_pos; have := hP.xi_pos; have := hP.om_pos; positivity)
    have h := mul_le_mul_of_nonneg_left this hP.C0N_pos.le
    calc P.C0N * P.L0 ≤ P.C0N * (P.W0N * P.xi * P.om) := h
      _ = P.G := by unfold G; ring
  have hfirst : 0 ≤ Bm * (P.L * P.n / P.D) * ((P.X 0 : ℝ) * (P.X 0 + 1)) := by
    have : 0 ≤ P.L := by unfold L; exact div_nonneg hP.mu_pos.le hP.c1_pos.le
    positivity
  -- `I < J`
  have hIJ : Fintype.card ({x // x ∈ P.Xset 0 0} × Mi) < Fintype.card (Fin (P.L0 + 1) × T) := by
    have h1 : (2 * (P.X 0 : ℝ) + 1) * Bm * ((2 + P.n * P.e1) * P.G) ≤
        ((P.L0 : ℝ) + 1) * cT * (P.G / 2) := by
      have : ((P.L0 : ℝ) + 1) * cT * (P.C0N * P.L0 / 2) ≤ ((P.L0 : ℝ) + 1) * cT * (P.G / 2) := by
        gcongr
      linarith
    have hI0 : 0 ≤ (2 * (P.X 0 : ℝ) + 1) * Bm := by positivity
    have h2 : (2 * (P.X 0 : ℝ) + 1) * Bm * (2 * P.G) ≤
        (2 * (P.X 0 : ℝ) + 1) * Bm * ((2 + P.n * P.e1) * P.G) := by
      apply mul_le_mul_of_nonneg_left _ hI0
      have : 0 ≤ P.n * P.e1 * P.G := by positivity
      nlinarith
    have : (Fintype.card ({x // x ∈ P.Xset 0 0} × Mi) : ℝ) < Fintype.card (Fin (P.L0 + 1) × T) := by
      rw [hI, hJ]; nlinarith
    exact_mod_cast this
  obtain ⟨p, hp0, hpeq, hpb⟩ := matveev_lemma131 hIJ a P.qw (fun u ↦ exp_pos _)
  refine ⟨p, hp0, hpeq, ?_⟩
  rw [← hD] at hpb
  -- the product of the weights, `∏ q = e^{C₀|T|L₀(L₀+1)/2}`
  set z : ℝ := P.C0N * (cT * ((P.L0 : ℝ) * (P.L0 + 1) / 2)) with hz
  have hQ : ∏ u : Fin (P.L0 + 1) × T, P.qw u = exp z := by
    unfold qw
    rw [← exp_sum, hz]
    congr 1
    rw [← mul_sum, Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [← hcT, ← mul_sum, sum_fin_sub]
  have hq : (∏ u : Fin (P.L0 + 1) × T, P.qw u) ^ (1 / (Fintype.card (Fin (P.L0 + 1) × T) : ℝ)) =
      exp (P.C0N * P.L0 / 2) := by
    rw [hQ, ← exp_mul]
    congr 1
    rw [hz, hJ]; field_simp
  -- each factor of `Π`
  set f : {x // x ∈ P.Xset 0 0} × Mi → ℝ :=
    fun e ↦ P.L * P.n * |((e.1 : ℤ) : ℝ)| / P.D + 2 * P.G + P.n * P.e1 * P.G
    with hf
  have hmax : ∀ e : {x // x ∈ P.Xset 0 0} × Mi,
      max ((∏ u : Fin (P.L0 + 1) × T, P.qw u) ^ (1 / (Fintype.card (Fin (P.L0 + 1) × T) : ℝ)))
      (wLen P.qw (a e) ^ (1 / P.D)) ≤ exp (f e) := by
    intro e
    have hfe : 2 * P.G ≤ f e := by
      have : 0 ≤ P.L * P.n * |((e.1 : ℤ) : ℝ)| / P.D := by
        have : 0 ≤ P.L := by unfold L; exact div_nonneg hP.mu_pos.le hP.c1_pos.le
        positivity
      have : 0 ≤ P.n * P.e1 * P.G := by positivity
      simp only [hf]; linarith
    refine max_le ?_ ?_
    · rw [hq]; exact exp_le_exp.mpr (by linarith)
    · have := ha e
      have := exp_pos (f e)
      simp only [hf] at *
      linarith
  have hprod : ∏ e : {x // x ∈ P.Xset 0 0} × Mi,
      max ((∏ u : Fin (P.L0 + 1) × T, P.qw u) ^ (1 / (Fintype.card (Fin (P.L0 + 1) × T) : ℝ)))
      (wLen P.qw (a e) ^ (1 / P.D)) ≤ exp z := by
    calc _ ≤ ∏ e : {x // x ∈ P.Xset 0 0} × Mi, exp (f e) :=
          prod_le_prod₀ (fun e _ ↦ le_max_of_le_left
            (by rw [hq]; exact (exp_pos _).le)) fun e _ ↦ hmax e
      _ = exp (∑ e : {x // x ∈ P.Xset 0 0} × Mi, f e) := (exp_sum _ _).symm
      _ ≤ exp z := by
          apply exp_le_exp.mpr
          have hs : ∑ e : {x // x ∈ P.Xset 0 0} × Mi, f e =
              Bm * (P.L * P.n / P.D) * ((P.X 0 : ℝ) * (P.X 0 + 1)) +
              (2 * (P.X 0 : ℝ) + 1) * Bm * ((2 + P.n * P.e1) * P.G) := by
            simp only [hf, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
            rw [← sum_div, ← mul_sum, hsumx]
            have : (Fintype.card ({x // x ∈ P.Xset 0 0} × Mi) : ℝ) = (2 * P.X 0 + 1) * Bm := hI
            rw [this]; ring
          rw [hs]
          calc _ ≤ ((P.L0 : ℝ) + 1) * cT * (P.C0N * P.L0 / 2) := hnum
            _ = z := by rw [hz]; ring
  -- the bracket of (13.1) is `≤ 1`
  have hbr0 : 0 ≤ (∏ u : Fin (P.L0 + 1) × T, P.qw u)⁻¹ * ∏ e : {x // x ∈ P.Xset 0 0} × Mi,
      max ((∏ u : Fin (P.L0 + 1) × T, P.qw u) ^
      (1 / (Fintype.card (Fin (P.L0 + 1) × T) : ℝ))) (wLen P.qw (a e) ^ (1 / P.D)) := by
    refine mul_nonneg (inv_nonneg.mpr (by rw [hQ]; exact (exp_pos _).le))
      (prod_nonneg fun e _ ↦ le_max_of_le_left (by rw [hq]; exact (exp_pos _).le))
  have hbr1 : (∏ u : Fin (P.L0 + 1) × T, P.qw u)⁻¹ * ∏ e : {x // x ∈ P.Xset 0 0} × Mi,
      max ((∏ u : Fin (P.L0 + 1) × T, P.qw u) ^
      (1 / (Fintype.card (Fin (P.L0 + 1) × T) : ℝ))) (wLen P.qw (a e) ^ (1 / P.D)) ≤ 1 := by
    rw [hQ, inv_mul_le_iff₀ (exp_pos _), mul_one]
    rw [← hQ] at hprod ⊢
    simpa [hQ] using hprod
  have hbr := rpow_le_one hbr0 hbr1
    (show 0 ≤ 1 / ((Fintype.card (Fin (P.L0 + 1) × T) : ℝ) -
        Fintype.card ({x // x ∈ P.Xset 0 0} × Mi)) by
      have : ((Fintype.card ({x // x ∈ P.Xset 0 0} × Mi) : ℕ) : ℝ) <
          Fintype.card (Fin (P.L0 + 1) × T) := by exact_mod_cast hIJ
      exact div_nonneg zero_le_one (by linarith))
  -- `√J ≤ e^{(n − ½)ε₁G}` and `|Δ|^{1/(2D)} ≤ e^{0.3ε₁G}`
  have hsJ : √(Fintype.card (Fin (P.L0 + 1) × T) : ℝ) ≤ exp ((2 * P.n - 1) * y / 2) := by
    rw [exp_half]
    apply sqrt_le_sqrt
    rw [hJ]
    exact hP.J_le (Nat.cast_nonneg _) hT'
  have hΔ : |(NumberField.discr K : ℝ)| ^ (1 / (2 * P.D)) ≤ exp (0.3 * y) := by
    have hΔ0 : 0 < |(NumberField.discr K : ℝ)| := by
      have := NumberField.discr_ne_zero K
      positivity
    rw [rpow_def_of_pos hΔ0]
    apply exp_le_exp.mpr
    have := hP.lemma142 α hdisc hD ha₀ hα ha₀B
    rw [hy]
    calc log |(NumberField.discr K : ℝ)| * (1 / (2 * P.D))
        = log |(NumberField.discr K : ℝ)| / (2 * P.D) := by ring
      _ ≤ 0.3 * P.e1 * P.G := this
      _ = 0.3 * (P.e1 * P.G) := by ring
  calc wLen (fun u ↦ (P.qw u)⁻¹) p ^ (1 / P.D)
      ≤ √(Fintype.card (Fin (P.L0 + 1) × T) : ℝ) *
          |(NumberField.discr K : ℝ)| ^ (1 / (2 * P.D)) * 1 := by
        refine hpb.trans ?_
        gcongr
    _ ≤ exp ((2 * P.n - 1) * y / 2) * exp (0.3 * y) * 1 := by
        gcongr
    _ ≤ exp (P.n * P.e1 * P.G) := by
        rw [mul_one, ← exp_add]
        apply exp_le_exp.mpr
        rw [hy]
        have : 0 ≤ P.e1 * P.G := by positivity
        nlinarith

end MData

end Matveev
