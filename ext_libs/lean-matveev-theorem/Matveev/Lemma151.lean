module

public import Matveev.AuxSystem
public import Matveev.Params15
public import Matveev.Lemma83
public import Matveev.Lemma152

/-!
# [M] Lemma 15.1, for `s = 0`

Blueprint M6c3c3 (see `docs/blueprint/m6c.md` for the plan). Lemma 15.1 bounds the
weighted lengths of the coefficient vectors (9.8):
`‖a(x, m)‖_{𝒬'} ≤ 0.02 exp((1/D)Ln|x| + 2G + nε₁G)`        (15.5)

Piece 1 (this section): for an integer vector `k` and any vector `δ`,
`‖kδ‖_w^{1/D} ≤ H(δ)^{1/D} √J max_u |k_u|w_u` (`wLen_int_mul_le`). By Lemma 13.2,
`‖kδ‖ ≤ H(δ)‖k‖`. At the archimedean places `v(k_u) = |k_u|`, and at the finite places
`v(k_u) ≤ 1`, so `‖k‖ ≤ (√(Σ_u (|k_u|w_u)²))^D`, and `√(Σ t_u²) ≤ √J max t_u`.
-/

@[expose] public section

open Height AdmissibleAbsValues Real Finset NumberField

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

/-- At an archimedean place, `v(k) = |k|` for `k ∈ ℤ`. -/
lemma arch_intCast {v : AbsoluteValue K ℝ} (hv : v ∈ archAbsVal (K := K)) (k : ℤ) :
    v (k : K) = |(k : ℝ)| := by
  have hv' : v ∈ multisetInfinitePlace K := hv
  obtain ⟨φ, rfl⟩ := mem_multisetInfinitePlace.mp hv'
  rw [place_apply, map_intCast, Complex.norm_intCast]

/-- At a finite place, `v(k) ≤ 1` for `k ∈ ℤ`. -/
lemma nonarch_intCast_le_one {v : AbsoluteValue K ℝ} (hv : v ∈ nonarchAbsVal (K := K)) (k : ℤ) :
    v (k : K) ≤ 1 :=
  (isNonarchimedean v hv).apply_intCast_le_one (by simp) (map_one v) (fun a ↦ map_neg_eq_map v a)

/-- `‖k‖_w ≤ (√(Σ_u (|k_u| w_u)²))^D` for an integer vector `k`. -/
lemma wLen_intCast_le {U : Type*} [Fintype U] (w : U → ℝ) (k : U → ℤ) :
    wLen w (fun u ↦ (k u : K)) ≤ √(∑ u, (|(k u : ℝ)| * w u) ^ 2) ^ Module.finrank ℚ K := by
  classical
  unfold wLen
  have hA : ((archAbsVal (K := K)).map fun v ↦ wArch w v (fun u ↦ (k u : K))) =
      (archAbsVal (K := K)).map fun _ ↦ √(∑ u, (|(k u : ℝ)| * w u) ^ 2) := by
    refine Multiset.map_congr rfl fun v hv ↦ ?_
    unfold wArch
    congr 1
    refine sum_congr rfl fun u _ ↦ ?_
    rw [arch_intCast hv]
  rw [hA, Multiset.map_const', Multiset.prod_replicate]
  have hcard : Multiset.card (archAbsVal (K := K)) = Module.finrank ℚ K :=
    totalWeight_eq_finrank K
  rw [hcard]
  have hE : 0 ≤ √(∑ u, (|(k u : ℝ)| * w u) ^ 2) ^ Module.finrank ℚ K := by positivity
  -- the finite part is at most `1`
  rcases eq_or_ne (fun u ↦ (k u : K)) 0 with h0 | h0
  · -- `k = 0`: the archimedean part vanishes
    have hk : ∀ u, k u = 0 := fun u ↦ by
      have := congrFun h0 u; simpa using this
    have : √(∑ u, (|(k u : ℝ)| * w u) ^ 2) = 0 := by simp [hk]
    rw [this, zero_pow (Module.finrank_pos (R := ℚ) (M := K)).ne', zero_mul]
  · have hF : ∏ᶠ v : nonarchAbsVal, ⨆ u, v.val (k u : K) ≤ 1 := by
      have h1 : ∏ᶠ _v : (nonarchAbsVal (K := K)), (1 : ℝ) = 1 := finprod_one
      rw [← h1]
      refine finprod_le_finprod₀ (hasFiniteMulSupport_iSup h0)
        (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
        (by simp [Function.HasFiniteMulSupport]) fun v ↦ ?_
      rcases isEmpty_or_nonempty U with hU | hU
      · simp
      exact ciSup_le fun u ↦ nonarch_intCast_le_one v.prop (k u)
    calc √(∑ u, (|(k u : ℝ)| * w u) ^ 2) ^ Module.finrank ℚ K *
          ∏ᶠ v : nonarchAbsVal, ⨆ u, v.val (k u : K)
        ≤ √(∑ u, (|(k u : ℝ)| * w u) ^ 2) ^ Module.finrank ℚ K * 1 :=
          mul_le_mul_of_nonneg_left hF hE
      _ = _ := mul_one _

/-- `√(Σ_u t_u²) ≤ √J · max_u t_u` for `t ≥ 0`. -/
lemma sqrt_sum_sq_le {U : Type*} [Fintype U] [Nonempty U] (t : U → ℝ) (ht : ∀ u, 0 ≤ t u) :
    √(∑ u, t u ^ 2) ≤ √(Fintype.card U : ℝ) * ⨆ u, t u := by
  have hM : ∀ u, t u ≤ ⨆ u, t u := fun u ↦ Finite.le_ciSup_of_le u le_rfl
  have hM0 : 0 ≤ ⨆ u, t u := (ht (Classical.arbitrary U)).trans (hM _)
  rw [← sqrt_sq hM0, ← sqrt_mul (Nat.cast_nonneg _)]
  apply sqrt_le_sqrt
  calc ∑ u, t u ^ 2 ≤ ∑ _u : U, (⨆ u, t u) ^ 2 :=
        sum_le_sum fun u _ ↦ pow_le_pow_left₀ (ht u) (hM u) 2
    _ = (Fintype.card U : ℝ) * (⨆ u, t u) ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- **Piece 1 of Lemma 15.1**: `‖kδ‖_w^{1/D} ≤ H(δ)^{1/D} √J max_u |k_u|w_u`. -/
theorem wLen_int_mul_le {U : Type*} [Fintype U] [Nonempty U] (w : U → ℝ) (hw : ∀ u, 0 ≤ w u)
    (k : U → ℤ) (δ : U → K) :
    wLen w (fun u ↦ (k u : K) * δ u) ^ (1 / (Module.finrank ℚ K : ℝ)) ≤
      mulHeight δ ^ (1 / (Module.finrank ℚ K : ℝ)) *
        (√(Fintype.card U : ℝ) * ⨆ u, |(k u : ℝ)| * w u) := by
  set D := Module.finrank ℚ K
  have hD : (0 : ℝ) < D := by exact_mod_cast Module.finrank_pos
  have e : (fun u ↦ (k u : K) * δ u) = δ * fun u ↦ (k u : K) := by
    funext u; simp [mul_comm]
  have h13 := wLen_mul_le w (archAbsVal_ne_zero K) δ (fun u ↦ (k u : K))
  rw [← e] at h13
  have hk := wLen_intCast_le (K := K) w k
  set E := √(∑ u, (|(k u : ℝ)| * w u) ^ 2) with hE
  have hE0 : 0 ≤ E := sqrt_nonneg _
  have hH0 : 0 ≤ mulHeight δ := (mulHeight_pos δ).le
  have h1 : wLen w (fun u ↦ (k u : K) * δ u) ≤ mulHeight δ * E ^ D :=
    h13.trans (mul_le_mul_of_nonneg_left hk hH0)
  have h2 : (mulHeight δ * E ^ D) ^ (1 / (D : ℝ)) = mulHeight δ ^ (1 / (D : ℝ)) * E := by
    rw [mul_rpow hH0 (by positivity), ← rpow_natCast, ← rpow_mul hE0]
    rw [show (D : ℝ) * (1 / D) = 1 by field_simp, rpow_one]
  have hsq : E ≤ √(Fintype.card U : ℝ) * ⨆ u, |(k u : ℝ)| * w u :=
    sqrt_sum_sq_le _ fun u ↦ mul_nonneg (abs_nonneg _) (hw u)
  calc wLen w (fun u ↦ (k u : K) * δ u) ^ (1 / (D : ℝ))
      ≤ (mulHeight δ * E ^ D) ^ (1 / (D : ℝ)) :=
        rpow_le_rpow (wLen_nonneg _ _) h1 (by positivity)
    _ = mulHeight δ ^ (1 / (D : ℝ)) * E := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)


/-! ### Piece 2: the binomial part -/

/-- `|Δ(r, k)| ≤ (|r| + k)^k/k!` for `r ∈ ℚ`. -/
lemma abs_mBinom_le (k : ℕ) (r : ℚ) :
    |(((mBinom ℚ k).eval r : ℚ) : ℝ)| ≤ (|(r : ℝ)| + k) ^ k / k.factorial := by
  rw [mBinom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  push_cast
  rw [abs_mul, abs_inv, Nat.abs_cast, abs_prod, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ∏ i ∈ range k, |(r : ℝ) + i| ≤ ∏ _i ∈ range k, (|(r : ℝ)| + k) := by
        refine prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i hi ↦ ?_
        have hik : (i : ℝ) ≤ k := by exact_mod_cast (mem_range.mp hi).le
        calc |(r : ℝ) + i| ≤ |(r : ℝ)| + |(i : ℝ)| := abs_add_le _ _
          _ ≤ |(r : ℝ)| + k := by rw [Nat.abs_cast]; linarith
    _ = (|(r : ℝ)| + k) ^ k := by rw [prod_const, card_range]

namespace MData

variable {P : MData}

lemma Valid.L_nonneg (hP : P.Valid) : 0 ≤ P.L := by
  unfold L; exact div_nonneg hP.mu_pos.le hP.c1_pos.le

/-- **Piece 2 of Lemma 15.1** (via Lemma 8.3 and (15.4)): `d₀(m₀)|Δ(y, m̃)| ≤ 0.01e^G` when
`m₀ + ‖m̃‖ ≤ M₀` and `Σ_j |y_j| ≤ (n − 1)BNL·1.5D ln(eD)(1 + 1/600)`. -/
theorem Valid.binom_bound (hP : P.Valid) {J : Type*} [Fintype J] (hH : 1 ≤ P.H)
    (m₀ : ℕ) (m : J → ℕ) (hm : m₀ + ∑ j, m j ≤ P.M0) (y : J → ℤ)
    (hy : ∑ j, |(y j : ℝ)| ≤ ((P.n : ℝ) - 1) * (P.Wq * P.L * (1 + 1 / 600))) :
    (d0 P.H hH m₀ P.L0 : ℝ) * |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)| ≤
      0.01 * exp P.G := by
  classical
  set M' := ∑ j, m j with hM'
  have hmu := hP.mu_pos
  have hW1 : 1 ≤ P.Wq := by have := hP.Wq_ge; linarith
  have hW0 : 0 < P.Wq := by linarith
  -- `|Δ(y, m̃)| ≤ γ₀^{M'}/M'!`
  have hsum : ∑ j, (|(y j : ℝ)| + m j) ≤ P.gam0 := by
    have hg := hP.gam0_bound
    have hx : 0 ≤ ((P.n : ℝ) - 1) * (P.L * (1 + P.B) / 2) := by
      have := hP.n_ge; have := hP.L_nonneg; have := hP.hB
      apply mul_nonneg (by linarith); positivity
    have hm' : (M' : ℝ) ≤ P.M0 := by exact_mod_cast (Nat.le_add_left _ _).trans hm
    have hcast : (∑ j, (m j : ℝ)) = (M' : ℝ) := by rw [hM']; push_cast; rfl
    rw [sum_add_distrib, hcast]
    linarith
  have hB1 : |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)| ≤ P.gam0 ^ M' / M'.factorial := by
    rw [abs_prod]
    calc ∏ j, |(((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)|
        ≤ ∏ j, (|(y j : ℝ)| + m j) ^ m j / (m j).factorial := by
          refine prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ ?_
          have := abs_mBinom_le (m j) (y j : ℚ)
          push_cast at this
          exact this
      _ ≤ (∑ j, (|(y j : ℝ)| + m j)) ^ M' / M'.factorial :=
          prod_pow_div_le _ (fun j ↦ by positivity) m
      _ ≤ P.gam0 ^ M' / M'.factorial := by
          gcongr
  -- `d₀(m₀) ≤ W^{m₀} ≤ W^{μ − M'}`
  have hd : (d0 P.H hH m₀ P.L0 : ℝ) ≤ P.Wq ^ (P.mu - M') := by
    have h1 := d0_le P.H hH m₀ P.L0
    have h2 : exp (1.03883 * P.H * m₀) ≤ exp (1.04 * P.H) ^ m₀ := by
      rw [← exp_natCast_mul]; apply exp_le_exp.mpr
      have : (0 : ℝ) ≤ P.H * m₀ := by positivity
      nlinarith
    have h3 : exp (1.04 * P.H) ^ m₀ ≤ P.Wq ^ m₀ :=
      pow_le_pow_left₀ (exp_pos _).le hP.exp_H_le m₀
    have h4 : P.Wq ^ m₀ ≤ P.Wq ^ (P.mu - M') := by
      rw [← rpow_natCast]
      apply rpow_le_rpow_of_exponent_le hW1
      have hM0 : (P.M0 : ℝ) ≤ P.mu := Nat.floor_le hmu.le
      have : ((m₀ + M' : ℕ) : ℝ) ≤ P.M0 := by exact_mod_cast hm
      push_cast at this
      linarith
    linarith
  -- assemble
  have hfac := pow_div_factorial_le M' hmu
  have hE := hP.eq154
  have e1 : (exp 1 * P.gam0 / P.mu) ^ P.mu = exp P.mu * P.Wq ^ P.mu := by
    rw [show exp 1 * P.gam0 / P.mu = exp 1 * P.Wq by unfold gam0; field_simp,
      mul_rpow (exp_pos 1).le hW0.le, exp_one_rpow]
  have e2 : P.Wq ^ (P.mu - M') * (P.gam0 ^ M' / M'.factorial) =
      P.Wq ^ P.mu * (P.mu ^ M' / M'.factorial) := by
    unfold gam0
    rw [rpow_sub hW0, rpow_natCast, mul_pow]
    field_simp
  have hB0 : 0 ≤ |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)| := abs_nonneg _
  calc (d0 P.H hH m₀ P.L0 : ℝ) * |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)|
      ≤ P.Wq ^ (P.mu - M') * (P.gam0 ^ M' / M'.factorial) :=
        mul_le_mul hd hB1 hB0 (rpow_nonneg hW0.le _)
    _ = P.Wq ^ P.mu * (P.mu ^ M' / M'.factorial) := e2
    _ ≤ P.Wq ^ P.mu * (1.1 / √(2 * π * P.mu) * exp P.mu) :=
        mul_le_mul_of_nonneg_left hfac (rpow_nonneg hW0.le _)
    _ = 1.1 / √(2 * π * P.mu) * (exp 1 * P.gam0 / P.mu) ^ P.mu := by rw [e1]; ring
    _ ≤ 0.01 * exp P.G := hE

end MData


/-! ### Piece 3a: the numerical fact `e(1 + 2^S(|x| + 1)/H) ≤ e^{C₀}` -/

/-- `ξ ≤ 2n²(2e²)^{n+1}e^{n+2.53}` for `n ≥ 2`, `κ ∈ {1, 2}`. -/
lemma xiP_le (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    xiP n κ ≤ 2 * (n : ℝ) ^ 2 * (2 * exp 1 ^ 2) ^ (n + 1) * exp ((n : ℝ) + 2.53) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [xiP_eq n κ (by rcases hκ with rfl | rfl <;> norm_num), xiCore_eq_Zf]
  have hZ := Zf_le n (by omega)
  have hp : ((n : ℝ) / 2) ^ κ ≤ ((n : ℝ) / 2) ^ 2 :=
    pow_le_pow_right₀ hn' (by rcases hκ with rfl | rfl <;> norm_num)
  have hE : exp ((κ : ℝ) + 0.53) ≤ exp 2.53 :=
    exp_le_exp.mpr (by rcases hκ with rfl | rfl <;> norm_num)
  have e : exp ((n : ℝ) + 2.53) = exp n * exp 2.53 := exp_add _ _
  calc Zf n * exp n * ((n : ℝ) / 2) ^ κ * exp ((κ : ℝ) + 0.53)
      ≤ (8 * (2 * exp 1 ^ 2) ^ (n + 1)) * exp n * ((n : ℝ) / 2) ^ 2 * exp 2.53 := by
        gcongr
    _ = 2 * (n : ℝ) ^ 2 * (2 * exp 1 ^ 2) ^ (n + 1) * exp ((n : ℝ) + 2.53) := by
        rw [e]; ring

namespace MData

variable {P : MData}

/-- `W₀ ≥ 18.5`, from (6.3). -/
lemma Valid.W0N_ge (hP : P.Valid) : 18.5 ≤ P.W0N := by
  have hlog2 : 0.69 ≤ log (P.n : ℝ) := by
    have h2 : log 2 ≤ log (P.n : ℝ) := log_le_log (by norm_num) hP.n_ge
    have := log_two_gt_d9
    linarith
  have := hP.h63; have := hP.W0_le; have := hP.logD; have := hP.n_ge
  linarith

/-- `H ≥ 0.85 W₀` (and so `H ≥ 1`). -/
lemma Valid.H_ge (hP : P.Valid) : 0.85 * P.W0N ≤ P.H := by
  have hW := hP.Wq_ge
  have e : 1.5 * P.B * P.N * P.D * log (exp 1 * P.D) = P.Wq := by unfold Wq; ring
  have hfl : 0.96 * log P.Wq - 1 ≤ (P.H : ℝ) := by
    unfold H; rw [e]
    have := Nat.lt_floor_add_one (0.96 * log P.Wq)
    linarith
  have hW0 := hP.W0N_eq_log
  have hlog2 : 0.69 ≤ log (P.n : ℝ) := by
    have h2 : log 2 ≤ log (P.n : ℝ) := log_le_log (by norm_num) hP.n_ge
    have := log_two_gt_d9
    linarith
  have hWbig : 18.5 ≤ P.W0N := by
    have := hP.h63; have := hP.W0_le; have := hP.logD; have := hP.n_ge
    linarith
  linarith

lemma Valid.one_le_H (hP : P.Valid) : 1 ≤ P.H := by
  have h := hP.H_ge
  have : (10 : ℝ) ≤ P.H := by
    have := hP.W0N_ge; linarith
  exact_mod_cast (show (1 : ℝ) ≤ P.H by linarith)

/-- **The numerical fact of Lemma 15.1**: `e(1 + 2^S(|x| + 1)/H) ≤ e^{C₀}` for `|x| ≤ X₀`. -/
theorem Valid.poly_point_le (hP : P.Valid) {x : ℝ} (hx : |x| ≤ P.X 0) :
    exp 1 * (1 + 2 ^ P.S * (|x| + 1) / P.H) ≤ exp P.C0N := by
  have hn := hP.n_ge
  have hD := hP.hD
  have hN := hP.N_ge
  have hL := hP.logeD
  have hc1 := hP.c1_pos
  have hW0 := hP.W0N_pos
  have hHW := hP.H_ge
  have hWbig : 18 ≤ P.W0N := by have := hP.W0N_ge; linarith
  have hH0 : (0 : ℝ) < P.H := by linarith
  have hS := two_pow_S_lt hP
  have hX := hP.two_X0_add_one_le
  have hSarg := hP.Sarg_ge
  have hc1' : P.c1 ≤ 2.001 * ((P.n : ℝ) + 1) := by
    have := eps0_le P.n P.κ hP.hn hP.hκ; unfold c1 e0; nlinarith
  have hc16 : 6 ≤ P.c1 := by have := hP.e0_pos; unfold c1; nlinarith
  -- `2^S(|x| + 1)/H ≤ 5 Sarg c₁ D`
  have hx1 : |x| + 1 ≤ 2 * P.c1 * P.D * P.W0N + 2 := by linarith
  have hq : 2 ^ P.S * (|x| + 1) / P.H ≤ 5 * P.Sarg * (P.c1 * P.D) := by
    rw [div_le_iff₀ hH0]
    have h1 : (2 : ℝ) ^ P.S * (|x| + 1) ≤ 2 * P.Sarg * (2 * P.c1 * P.D * P.W0N + 2) :=
      mul_le_mul hS.le hx1 (by positivity) (by positivity)
    have h2 : 2 * P.Sarg * (2 * P.c1 * P.D * P.W0N + 2) ≤
        5 * P.Sarg * (P.c1 * P.D) * (0.85 * P.W0N) := by
      have hcD : 6 ≤ P.c1 * P.D := by nlinarith
      have : 2 * (2 * P.c1 * P.D * P.W0N + 2) ≤ 5 * (P.c1 * P.D) * (0.85 * P.W0N) := by nlinarith
      nlinarith
    have h3 : 5 * P.Sarg * (P.c1 * P.D) * (0.85 * P.W0N) ≤ 5 * P.Sarg * (P.c1 * P.D) * P.H :=
      mul_le_mul_of_nonneg_left hHW (by positivity)
    linarith
  have hQ : exp 1 * (1 + 2 ^ P.S * (|x| + 1) / P.H) ≤ exp 1 * (6 * P.Sarg * (P.c1 * P.D)) := by
    have hcD : 1 ≤ P.c1 * P.D := by nlinarith
    have : 1 ≤ P.Sarg * (P.c1 * P.D) := one_le_mul_of_one_le_of_one_le hSarg hcD
    gcongr
    linarith
  refine hQ.trans ?_
  -- `e^{C₀} = e^{4.4n+7} n^{5.5} N D² ln(eD)`
  have hC : exp P.C0N =
      exp (4.4 * P.n + 7) * (P.n : ℝ) ^ (5.5 : ℝ) * P.N * P.D ^ 2 * log (exp 1 * P.D) := by
    unfold C0N
    rw [exp_log]
    have := rpow_pos_of_pos (show (0 : ℝ) < P.n by linarith) (5.5 : ℝ)
    positivity
  rw [hC]
  -- reduce to `3 e^{−2} n² ξ c₁ ≤ e^{4.4n+7} n^{5.5}`
  have hn55 : (P.n : ℝ) ^ (5 : ℕ) ≤ (P.n : ℝ) ^ (5.5 : ℝ) := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hxi := xiP_le P.n P.κ hP.hn hP.hκ
  have h27 : (2 * exp 1 ^ 2) ^ (P.n + 1) ≤ exp (2.7 * ((P.n : ℝ) + 1)) := by
    calc (2 * exp 1 ^ 2) ^ (P.n + 1) ≤ exp 2.7 ^ (P.n + 1) :=
          pow_le_pow_left₀ (by positivity) two_exp_sq_le_exp27 _
      _ = exp (2.7 * ((P.n : ℝ) + 1)) := by rw [← exp_natCast_mul]; push_cast; ring_nf
  have hxi' : P.xi ≤ 2 * (P.n : ℝ) ^ 2 * exp (3.7 * P.n + 5.23) := by
    have e : exp (2.7 * ((P.n : ℝ) + 1)) * exp ((P.n : ℝ) + 2.53) = exp (3.7 * P.n + 5.23) := by
      rw [← exp_add]; ring_nf
    calc P.xi ≤ 2 * (P.n : ℝ) ^ 2 * (2 * exp 1 ^ 2) ^ (P.n + 1) * exp ((P.n : ℝ) + 2.53) := hxi
      _ ≤ 2 * (P.n : ℝ) ^ 2 * exp (2.7 * ((P.n : ℝ) + 1)) * exp ((P.n : ℝ) + 2.53) := by
          gcongr
      _ = 2 * (P.n : ℝ) ^ 2 * exp (3.7 * P.n + 5.23) := by rw [mul_assoc _ (exp _), e]
  have hSdef : P.Sarg = 0.5 * exp (-3) * (P.n : ℝ) ^ 2 * P.xi * P.N * P.D * log (exp 1 * P.D) := rfl
  -- the key inequality in `n`
  have hkey : exp 1 * (6 * (0.5 * exp (-3) * (P.n : ℝ) ^ 2 * P.xi) * P.c1) ≤
      exp (4.4 * P.n + 7) * (P.n : ℝ) ^ (5 : ℕ) := by
    have e1 : exp 1 * exp (-3) = exp (-2) := by rw [← exp_add]; norm_num
    have e2 : exp (-2) * exp (3.7 * (P.n : ℝ) + 5.23) = exp (3.7 * P.n + 3.23) := by
      rw [← exp_add]; ring_nf
    have hb : exp 1 * (6 * (0.5 * exp (-3) * (P.n : ℝ) ^ 2 * P.xi) * P.c1) ≤
        3 * exp (-2) * (P.n : ℝ) ^ 2 * (2 * (P.n : ℝ) ^ 2 * exp (3.7 * P.n + 5.23)) *
          (2.001 * ((P.n : ℝ) + 1)) := by
      have : exp 1 * (6 * (0.5 * exp (-3) * (P.n : ℝ) ^ 2 * P.xi) * P.c1) =
          3 * (exp 1 * exp (-3)) * (P.n : ℝ) ^ 2 * P.xi * P.c1 := by ring
      rw [this, e1]
      have := hP.xi_pos
      gcongr
    have hb2 : 3 * exp (-2) * (P.n : ℝ) ^ 2 * (2 * (P.n : ℝ) ^ 2 * exp (3.7 * P.n + 5.23)) *
          (2.001 * ((P.n : ℝ) + 1)) =
        12.006 * ((P.n : ℝ) ^ 4 * ((P.n : ℝ) + 1)) * exp (3.7 * P.n + 3.23) := by
      rw [← e2]; ring
    have hpoly : 12.006 * ((P.n : ℝ) ^ 4 * ((P.n : ℝ) + 1)) ≤ 18.01 * (P.n : ℝ) ^ 5 := by
      nlinarith [pow_pos (show (0 : ℝ) < P.n by linarith) 4]
    have h9 : (18.01 : ℝ) * exp (3.7 * P.n + 3.23) ≤ exp (4.4 * P.n + 7) := by
      have : (18.01 : ℝ) ≤ exp (0.7 * P.n + 3.77) := by
        have h5 : exp 5 ≤ exp (0.7 * (P.n : ℝ) + 3.77) := exp_le_exp.mpr (by linarith)
        have e5 : exp 5 = exp 1 ^ 5 := by rw [← exp_natCast_mul]; norm_num
        have h27 : (2.7 : ℝ) ^ 5 ≤ exp 1 ^ 5 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 5
        rw [e5] at h5
        linarith [show (18.01 : ℝ) ≤ 2.7 ^ 5 by norm_num]
      calc (18.01 : ℝ) * exp (3.7 * P.n + 3.23) ≤ exp (0.7 * P.n + 3.77) * exp (3.7 * P.n + 3.23) :=
            mul_le_mul_of_nonneg_right this (exp_pos _).le
        _ = exp (4.4 * P.n + 7) := by rw [← exp_add]; ring_nf
    calc exp 1 * (6 * (0.5 * exp (-3) * (P.n : ℝ) ^ 2 * P.xi) * P.c1)
        ≤ 12.006 * ((P.n : ℝ) ^ 4 * ((P.n : ℝ) + 1)) * exp (3.7 * P.n + 3.23) := hb.trans hb2.le
      _ ≤ 18.01 * (P.n : ℝ) ^ 5 * exp (3.7 * P.n + 3.23) :=
          mul_le_mul_of_nonneg_right hpoly (exp_pos _).le
      _ = (P.n : ℝ) ^ 5 * (18.01 * exp (3.7 * P.n + 3.23)) := by ring
      _ ≤ (P.n : ℝ) ^ 5 * exp (4.4 * P.n + 7) := by gcongr
      _ = exp (4.4 * P.n + 7) * (P.n : ℝ) ^ (5 : ℕ) := by ring
  have hR : 0 ≤ (P.N : ℝ) * P.D ^ 2 * log (exp 1 * P.D) := by positivity
  calc exp 1 * (6 * P.Sarg * (P.c1 * P.D))
      = exp 1 * (6 * (0.5 * exp (-3) * (P.n : ℝ) ^ 2 * P.xi) * P.c1) *
          ((P.N : ℝ) * P.D ^ 2 * log (exp 1 * P.D)) := by rw [hSdef]; ring
    _ ≤ exp (4.4 * P.n + 7) * (P.n : ℝ) ^ (5 : ℕ) * ((P.N : ℝ) * P.D ^ 2 * log (exp 1 * P.D)) :=
        mul_le_mul_of_nonneg_right hkey hR
    _ ≤ exp (4.4 * P.n + 7) * (P.n : ℝ) ^ (5.5 : ℝ) *
          ((P.N : ℝ) * P.D ^ 2 * log (exp 1 * P.D)) := by
        gcongr
    _ = _ := by ring

end MData


/-! ### Piece 3b: the polynomial part -/

lemma map_mBinom (k : ℕ) : (mBinom ℚ k).map (algebraMap ℚ ℂ) = mBinom ℂ k := by
  simp [mBinom, Polynomial.map_mul, Polynomial.map_prod]

lemma map_genBinom (H l : ℕ) : (genBinom ℚ H l).map (algebraMap ℚ ℂ) = genBinom ℂ H l := by
  rw [genBinom, genBinom, Polynomial.map_mul, Polynomial.map_pow, map_mBinom, map_mBinom]

lemma natDegree_mBinom_le (R : Type*) [Field R] (k : ℕ) : (mBinom R k).natDegree ≤ k := by
  unfold mBinom
  refine (Polynomial.natDegree_C_mul_le ((k.factorial : R)⁻¹) _).trans ?_
  refine (Polynomial.natDegree_prod_le (range k)
    (fun i : ℕ ↦ Polynomial.X + Polynomial.C (i : R))).trans ?_
  have : ∀ i ∈ range k, (Polynomial.X + Polynomial.C (i : R)).natDegree ≤ (1 : ℕ) :=
    fun i _ ↦ (Polynomial.natDegree_X_add_C (i : R)).le
  refine (sum_le_sum this).trans ?_
  simp

lemma natDegree_genBinom_le (R : Type*) [Field R] (H l : ℕ) :
    (genBinom R H l).natDegree ≤ l := by
  unfold genBinom
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 := Polynomial.natDegree_pow_le (p := mBinom R H) (n := l / H)
  have h2 := natDegree_mBinom_le R H
  have h3 := natDegree_mBinom_le R (l % H)
  calc (mBinom R H ^ (l / H)).natDegree + (mBinom R (l % H)).natDegree
      ≤ l / H * H + l % H := add_le_add (h1.trans (Nat.mul_le_mul_left _ h2)) h3
    _ = l := by rw [mul_comm]; exact Nat.div_add_mod l H

/-- The value of a Hasse derivative of `Δ(·, l, H)` at a rational point, as a complex number. -/
lemma hasse_genBinom_cast (k H l : ℕ) (r : ℚ) :
    ((((Polynomial.hasseDeriv k (genBinom ℚ H l)).eval r : ℚ) : ℂ)) =
      (Polynomial.hasseDeriv k (genBinom ℂ H l)).eval (r : ℂ) := by
  rw [← map_genBinom, Polynomial.hasseDeriv_map, Polynomial.eval_map,
    show ((r : ℚ) : ℂ) = algebraMap ℚ ℂ r from rfl, Polynomial.eval₂_hom]
  rfl

lemma exp_div_exp_sub_one_le : exp 1 / (exp 1 - 1) ≤ 1.6 := by
  have := exp_one_gt_d9
  rw [div_le_iff₀ (by linarith)]
  linarith

namespace MData

variable {P : MData}

/-- **Piece 3 of Lemma 15.1** (Lemma 8.2): for `l₀ ≤ L₀` and `|x| ≤ X₀`,
`|Δ^{[m₀]}(2^S x, l₀, H)| e^{C₀(L₀−l₀)} ≤ 1.6e^{0.4ε₁G}e^G`. -/
theorem Valid.poly_bound (hP : P.Valid) (hH : 1 ≤ P.H) (m₀ l₀ : ℕ) (hl₀ : l₀ ≤ P.L0) (x : ℤ)
    (hx : |(x : ℝ)| ≤ P.X 0) :
    |(((Polynomial.hasseDeriv m₀ (genBinom ℚ P.H l₀)).eval ((2 ^ P.S * x : ℤ) : ℚ) : ℚ) : ℝ)| *
        exp (P.C0N * ((P.L0 : ℝ) - l₀)) ≤ 1.6 * exp (0.4 * (P.e1 * P.G)) * exp P.G := by
  set c : ℂ := (2 : ℂ) ^ P.S with hc
  set z : ℂ := (x : ℂ) with hz
  set Q : ℝ := exp 1 * (1 + ‖c‖ * (‖z‖ + 1) / P.H) with hQ
  have hcn : ‖c‖ = 2 ^ P.S := by rw [hc, norm_pow]; simp
  have hzn : ‖z‖ = |(x : ℝ)| := by rw [hz, Complex.norm_intCast]
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  have hQe : Q ≤ exp P.C0N := by
    rw [hQ, hcn, hzn]
    exact hP.poly_point_le hx
  -- the value as a complex number
  set h : ℝ := |(((Polynomial.hasseDeriv m₀ (genBinom ℚ P.H l₀)).eval
      ((2 ^ P.S * x : ℤ) : ℚ) : ℚ) : ℝ)| with hh
  have hhc : h = ‖(Polynomial.hasseDeriv m₀ (genBinom ℂ P.H l₀)).eval (c * z)‖ := by
    have key : (Polynomial.hasseDeriv m₀ (genBinom ℂ P.H l₀)).eval (c * z) =
        ((((Polynomial.hasseDeriv m₀ (genBinom ℚ P.H l₀)).eval ((2 ^ P.S * x : ℤ) : ℚ) : ℚ)) : ℂ) := by
      rw [hasse_genBinom_cast]
      congr 1
      rw [hc, hz]; push_cast; ring
    rw [key, hh, Complex.norm_ratCast]
  -- Lemma 8.2: `h ≤ 1.6 e^{H/e} Q^{l₀}`
  have h82 : h ≤ 1.6 * exp (P.H / exp 1) * Q ^ l₀ := by
    rcases Nat.lt_or_ge l₀ m₀ with hlt | hge
    · -- `m₀ > deg`: the Hasse derivative vanishes
      have h0 : Polynomial.hasseDeriv m₀ (genBinom ℚ P.H l₀) = 0 :=
        Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _
          (lt_of_le_of_lt (natDegree_genBinom_le ℚ P.H l₀) hlt)
      rw [hh, h0]; simp; positivity
    · have hsum := sum_genBinom_hasse_le P.H hH c z P.L0
      have hterm : (1 + ‖c‖) ^ m₀ * ‖(Polynomial.hasseDeriv m₀ (genBinom ℂ P.H l₀)).eval (c * z)‖ /
          Q ^ l₀ ≤ exp 1 / (exp 1 - 1) * exp (P.H / exp 1) := by
        refine le_trans ?_ hsum
        have hin : (1 + ‖c‖) ^ m₀ * ‖(Polynomial.hasseDeriv m₀ (genBinom ℂ P.H l₀)).eval (c * z)‖ ≤
            ∑ k ∈ range (l₀ + 1), (1 + ‖c‖) ^ k *
              ‖(Polynomial.hasseDeriv k (genBinom ℂ P.H l₀)).eval (c * z)‖ :=
          single_le_sum (f := fun k ↦ (1 + ‖c‖) ^ k *
              ‖(Polynomial.hasseDeriv k (genBinom ℂ P.H l₀)).eval (c * z)‖)
            (fun k _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_of_le hge))
        calc (1 + ‖c‖) ^ m₀ * ‖(Polynomial.hasseDeriv m₀ (genBinom ℂ P.H l₀)).eval (c * z)‖ /
              Q ^ l₀
            ≤ (∑ k ∈ range (l₀ + 1), (1 + ‖c‖) ^ k *
              ‖(Polynomial.hasseDeriv k (genBinom ℂ P.H l₀)).eval (c * z)‖) / Q ^ l₀ :=
              div_le_div_of_nonneg_right hin (by positivity)
          _ ≤ _ := single_le_sum (f := fun l ↦ (∑ k ∈ range (l + 1), (1 + ‖c‖) ^ k *
              ‖(Polynomial.hasseDeriv k (genBinom ℂ P.H l)).eval (c * z)‖) / Q ^ l)
              (fun l _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_of_le hl₀))
      have h1 : 1 ≤ (1 + ‖c‖) ^ m₀ := one_le_pow₀ (by linarith [norm_nonneg c])
      have hn0 : 0 ≤ ‖(Polynomial.hasseDeriv m₀ (genBinom ℂ P.H l₀)).eval (c * z)‖ := norm_nonneg _
      rw [div_le_iff₀ (by positivity)] at hterm
      rw [hhc]
      have := exp_div_exp_sub_one_le
      have hE := exp_pos (P.H / exp 1)
      have hQl := pow_pos hQ0 l₀
      calc ‖(Polynomial.hasseDeriv m₀ (genBinom ℂ P.H l₀)).eval (c * z)‖
          ≤ (1 + ‖c‖) ^ m₀ * ‖(Polynomial.hasseDeriv m₀ (genBinom ℂ P.H l₀)).eval (c * z)‖ :=
            le_mul_of_one_le_left hn0 h1
        _ ≤ exp 1 / (exp 1 - 1) * exp (P.H / exp 1) * Q ^ l₀ := hterm
        _ ≤ 1.6 * exp (P.H / exp 1) * Q ^ l₀ := by gcongr
  -- `Q^{l₀} e^{C₀(L₀−l₀)} ≤ e^{C₀L₀} ≤ e^G`
  have hQL : Q ^ l₀ * exp (P.C0N * ((P.L0 : ℝ) - l₀)) ≤ exp P.G := by
    have hC0L0 : P.C0N * P.L0 ≤ P.G := by
      have : (P.L0 : ℝ) ≤ P.W0N * P.xi * P.om :=
        Nat.floor_le (by have := hP.W0N_pos; have := hP.xi_pos; have := hP.om_pos; positivity)
      have h := mul_le_mul_of_nonneg_left this hP.C0N_pos.le
      calc P.C0N * P.L0 ≤ P.C0N * (P.W0N * P.xi * P.om) := h
        _ = P.G := by unfold G; ring
    calc Q ^ l₀ * exp (P.C0N * ((P.L0 : ℝ) - l₀))
        ≤ exp P.C0N ^ l₀ * exp (P.C0N * ((P.L0 : ℝ) - l₀)) := by gcongr
      _ = exp (P.C0N * P.L0) := by rw [← exp_natCast_mul, ← exp_add]; ring_nf
      _ ≤ exp P.G := exp_le_exp.mpr hC0L0
  have hHe : exp (P.H / exp 1) ≤ exp (0.4 * (P.e1 * P.G)) := exp_le_exp.mpr hP.H_div_e_le
  have he0 := exp_pos (P.C0N * ((P.L0 : ℝ) - l₀))
  calc h * exp (P.C0N * ((P.L0 : ℝ) - l₀))
      ≤ 1.6 * exp (P.H / exp 1) * Q ^ l₀ * exp (P.C0N * ((P.L0 : ℝ) - l₀)) :=
        mul_le_mul_of_nonneg_right h82 he0.le
    _ = 1.6 * exp (P.H / exp 1) * (Q ^ l₀ * exp (P.C0N * ((P.L0 : ℝ) - l₀))) := by ring
    _ ≤ 1.6 * exp (0.4 * (P.e1 * P.G)) * exp P.G := by gcongr

end MData


/-! ### Piece 4: Lemma 15.1 for `s = 0` -/

namespace MData

variable {P : MData}

/-- `|y_j| ≤ BNL·1.5D ln(eD)(1 + 1/600)` for `y_j = b_{j₀}k_j − b_jk_{j₀}`, `k = N(l − w₀)`. -/
lemma Valid.y_bound (hP : P.Valid) {ι : Type*} {A : ι → ℝ} (hA : ∀ j, 0 < A j)
    (hA53 : ∀ j, 1 / A j ≤ 1.5 * P.D * log (exp 1 * P.D)) (hA600 : ∀ j, 600 * A j ≤ P.N * P.L)
    {b : ι → ℤ} {j₀ : ι} (hb : ∀ j, |(b j : ℝ)| * A j ≤ P.B * A j₀) {k : ι → ℤ}
    (hk : ∀ j, |(k j : ℝ)| ≤ P.N * P.L / (2 * A j) + 1 / 2) (j : ι) :
    |((b j₀ * k j - b j * k j₀ : ℤ) : ℝ)| ≤ P.Wq * P.L * (1 + 1 / 600) := by
  have hAj := hA j
  have hA0 := hA j₀
  have hNL : 0 < P.N * P.L := by
    have := hP.L_nonneg; have := hA600 j; linarith
  have hbj₀ : |(b j₀ : ℝ)| ≤ P.B := by
    have := hb j₀; exact le_of_mul_le_mul_right this hA0
  have hbj : |(b j : ℝ)| ≤ P.B * A j₀ / A j := by
    rw [le_div_iff₀ hAj]; exact hb j
  -- `½(NL/A + 1) ≤ (NL/(2A))(1 + 1/600)` whenever `600A ≤ NL`
  have half_le : ∀ a, 0 < a → 600 * a ≤ P.N * P.L →
      P.N * P.L / (2 * a) + 1 / 2 ≤ P.N * P.L / (2 * a) * (1 + 1 / 600) := by
    intro a ha h600
    have : 1 / 2 ≤ P.N * P.L / (2 * a) * (1 / 600) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have h1 : |(b j₀ : ℝ)| * |(k j : ℝ)| ≤ P.B * (P.N * P.L / (2 * A j) * (1 + 1 / 600)) :=
    mul_le_mul hbj₀ ((hk j).trans (half_le _ hAj (hA600 j))) (abs_nonneg _) (by linarith [hP.hB])
  have h2 : |(b j : ℝ)| * |(k j₀ : ℝ)| ≤
      P.B * A j₀ / A j * (P.N * P.L / (2 * A j₀) * (1 + 1 / 600)) :=
    mul_le_mul hbj ((hk j₀).trans (half_le _ hA0 (hA600 j₀))) (abs_nonneg _)
      (by have := hP.hB; positivity)
  have e2 : P.B * A j₀ / A j * (P.N * P.L / (2 * A j₀) * (1 + 1 / 600)) =
      P.B * (P.N * P.L / (2 * A j) * (1 + 1 / 600)) := by field_simp
  have hsum : |((b j₀ * k j - b j * k j₀ : ℤ) : ℝ)| ≤
      P.B * (P.N * P.L / A j) * (1 + 1 / 600) := by
    push_cast
    calc |(b j₀ : ℝ) * k j - b j * k j₀| ≤ |(b j₀ : ℝ) * k j| + |(b j : ℝ) * k j₀| := abs_sub _ _
      _ = |(b j₀ : ℝ)| * |(k j : ℝ)| + |(b j : ℝ)| * |(k j₀ : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ P.B * (P.N * P.L / (2 * A j) * (1 + 1 / 600)) +
          P.B * (P.N * P.L / (2 * A j) * (1 + 1 / 600)) :=
          add_le_add h1 (h2.trans e2.le)
      _ = P.B * (P.N * P.L / A j) * (1 + 1 / 600) := by field_simp; ring
  refine hsum.trans ?_
  have hW : P.B * (P.N * P.L / A j) ≤ P.Wq * P.L := by
    have e : P.B * (P.N * P.L / A j) = P.B * P.N * P.L * (1 / A j) := by ring
    rw [e]
    have : P.Wq = P.B * P.N * 1.5 * P.D * log (exp 1 * P.D) := rfl
    rw [this]
    have hB0 : 0 ≤ P.B * P.N * P.L := by
      have := hP.hB; have := hP.N_ge; have := hP.L_nonneg; positivity
    calc P.B * P.N * P.L * (1 / A j) ≤ P.B * P.N * P.L * (1.5 * P.D * log (exp 1 * P.D)) :=
          mul_le_mul_of_nonneg_left (hA53 j) hB0
      _ = _ := by ring
  gcongr

end MData


namespace MData

variable {P : MData}

set_option maxHeartbeats 1000000 in -- a long assembly of the pieces
/-- **[M] Lemma 15.1** for `s = 0`: the bound (15.5) on the coefficient vectors (9.8),
`‖a(x, m)‖_{𝒬'} ≤ 0.02 exp((1/D)Ln|x| + 2G + nε₁G)` for `x ∈ 𝒳₀`, `‖m‖ ≤ M₀`. The hypotheses
on `A`, `b`, `𝓛₀` are those of [M] §§10–15: `A_j ≥ logHeight₁ α_j`, (5.3), `NL/A_j ≥ 600`,
`|b_j|A_j ≤ BA_{j₀}`, `𝓛₀ ⊆ 𝒲` and `|𝓛₀| ≤ X + 1`. -/
theorem Valid.lemma151 (hP : P.Valid) {K : Type*} [Field K] [NumberField K] {σ : K →+* ℂ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → K} {ℓ : ι → ℂ}
    (hD : P.D = Module.finrank ℚ K) (hn : P.n = Fintype.card ι)
    (hN : (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0)
    (hNdef : P.N = (intLattice ι).relIndex (fracMult σ α ℓ)) (hα : ∀ j, α j ≠ 0)
    {A : ι → ℝ} (hA : ∀ j, 0 < A j) (hAh : ∀ j, logHeight₁ (α j) ≤ A j)
    (hA53 : ∀ j, 1 / A j ≤ 1.5 * P.D * log (exp 1 * P.D)) (hA600 : ∀ j, 600 * A j ≤ P.N * P.L)
    {b : ι → ℤ} {j₀ : ι} (hb : ∀ j, |(b j : ℝ)| * A j ≤ P.B * A j₀)
    {v₀ : ι → ℝ} {𝓛 : Finset (ι → ℝ)} (h𝓛 : ∀ l ∈ 𝓛, l - v₀ ∈ fracMult σ α ℓ)
    (hne : 𝓛.Nonempty) (hbox : ∀ l ∈ 𝓛, ∀ j, |l j| ≤ P.L / (2 * A j))
    (hcard : (𝓛.card : ℝ) ≤ P.Xc + 1)
    (x : ℤ) (hx : x ∈ P.Xset 0 0) (m : ι → ℕ) (hm : ∑ j, m j ≤ P.M0) :
    wLen P.qw (coeff P.H hP.one_le_H P.L0 P.S b j₀ v₀ 𝓛 h𝓛 hN x m) ^ (1 / P.D) ≤
      0.02 * exp (P.L * P.n * |(x : ℝ)| / P.D + 2 * P.G + P.n * P.e1 * P.G) := by
  classical
  have hH := hP.one_le_H
  have hD0 : 0 < P.D := by linarith [hP.hD]
  set y := P.e1 * P.G with hy
  have hy0 : 0 < y := by have := hP.e1_pos; have := hP.G_pos; positivity
  -- the integer parts
  have hpI : ∀ u : Fin (P.L0 + 1) × {l // l ∈ 𝓛}, ∃ k : ℤ,
      polyPart P.H hH P.L0 P.S (m j₀) u.1 x = k :=
    fun u ↦ polyPart_isInt _ hH _ _ _ _ (Nat.lt_succ_iff.mp u.1.2) x
  have hbI : ∀ u : Fin (P.L0 + 1) × {l // l ∈ 𝓛}, ∃ k : ℤ,
      binomPart b j₀ (kInt (h𝓛 u.2.1 u.2.2) hN) m = k :=
    fun u ↦ binomPart_isInt b j₀ _ m
  choose kp hkp using hpI
  choose kb hkb using hbI
  set kU : Fin (P.L0 + 1) × {l // l ∈ 𝓛} → ℤ := fun u ↦ kp u * kb u with hkU
  set δ : Fin (P.L0 + 1) × {l // l ∈ 𝓛} → K := fun u ↦ expVec σ α ℓ v₀ 𝓛 h𝓛 x u.2 with hδ
  have hcoeff : coeff P.H hH P.L0 P.S b j₀ v₀ 𝓛 h𝓛 hN x m = fun u ↦ (kU u : K) * δ u := by
    funext u
    simp only [coeff, hkp, hkb, hkU, hδ]
    rw [map_mul, map_intCast, map_intCast]
    push_cast
    ring
  have : Nonempty {l // l ∈ 𝓛} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have hqw : ∀ u : Fin (P.L0 + 1) × {l // l ∈ 𝓛}, 0 ≤ P.qw u := fun u ↦ (exp_pos _).le
  have h1 := wLen_int_mul_le P.qw hqw kU δ
  rw [← hD] at h1
  rw [hcoeff]
  -- the height of the exponential part
  have hHt : mulHeight δ ^ (1 / P.D) ≤ exp (P.n * |(x : ℝ)| * P.L / P.D) := by
    have hc : mulHeight δ ≤ mulHeight (expVec σ α ℓ v₀ 𝓛 h𝓛 x) :=
      mulHeight_comp_le Prod.snd (expVec σ α ℓ v₀ 𝓛 h𝓛 x)
    have hl := logHeight_expVec_le hα h𝓛 hne hA hAh hbox x
    rw [logHeight_eq_log_mulHeight, log_le_iff_le_exp (mulHeight_pos _)] at hl
    rw [← hn] at hl
    calc mulHeight δ ^ (1 / P.D) ≤ exp (P.n * |(x : ℝ)| * P.L) ^ (1 / P.D) :=
          rpow_le_rpow (mulHeight_pos _).le (hc.trans hl) (by positivity)
      _ = exp (P.n * |(x : ℝ)| * P.L / P.D) := by rw [← exp_mul]; ring_nf
  -- `√J ≤ e^{(n − ½)ε₁G}`
  have hJ : √(Fintype.card (Fin (P.L0 + 1) × {l // l ∈ 𝓛}) : ℝ) ≤
      exp ((2 * P.n - 1) * y / 2) := by
    rw [exp_half]
    apply sqrt_le_sqrt
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    push_cast
    exact hP.J_le (Nat.cast_nonneg _) hcard
  -- the maximum of `|k_u| q_u`
  have hxX : |(x : ℝ)| ≤ P.X 0 := by
    have h00 : P.Xset 0 0 = Icc (-(P.X 0 : ℤ)) (P.X 0) := by simp [Xset]
    rw [h00, mem_Icc] at hx
    have : |x| ≤ (P.X 0 : ℤ) := abs_le.mpr hx
    exact_mod_cast this
  have hNpos : 0 < (intLattice ι).relIndex (fracMult σ α ℓ) := Nat.pos_of_ne_zero hN
  have hmax : ⨆ u, |(kU u : ℝ)| * P.qw u ≤
      (1.6 * exp (0.4 * y) * exp P.G) * (0.01 * exp P.G) := by
    refine ciSup_le fun u ↦ ?_
    -- split `|k_u| q_u`
    have hk : (kU u : ℝ) = (polyPart P.H hH P.L0 P.S (m j₀) u.1 x : ℝ) *
        (binomPart b j₀ (kInt (h𝓛 u.2.1 u.2.2) hN) m : ℝ) := by
      simp only [hkU, hkp, hkb]; push_cast; ring
    have hpp : |(polyPart P.H hH P.L0 P.S (m j₀) u.1 x : ℝ)| =
        (d0 P.H hH (m j₀) P.L0 : ℝ) * |(((Polynomial.hasseDeriv (m j₀) (genBinom ℚ P.H u.1)).eval
          ((2 ^ P.S * x : ℤ) : ℚ) : ℚ) : ℝ)| := by
      rw [polyPart]; push_cast; rw [abs_mul, Nat.abs_cast]
    -- the polynomial part
    have hP1 := hP.poly_bound hH (m j₀) u.1 (Nat.lt_succ_iff.mp u.1.2) x hxX
    -- the binomial part, over `J = {j // j ∈ univ.erase j₀}`
    set J := {j // j ∈ (univ : Finset ι).erase j₀}
    have hkI : ∀ j, |((kInt (h𝓛 u.2.1 u.2.2) hN j : ℤ) : ℝ)| ≤ P.N * P.L / (2 * A j) + 1 / 2 := by
      intro j
      have hs := kInt_spec (h𝓛 u.2.1 u.2.2) hN j
      rw [← hs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hw := abs_shift_le hNpos v₀ j
      have hl := hbox u.2.1 u.2.2 j
      have hR0 : (0 : ℝ) < (intLattice ι).relIndex (fracMult σ α ℓ) := by exact_mod_cast hNpos
      calc ((intLattice ι).relIndex (fracMult σ α ℓ) : ℝ) *
            |u.2.1 j - shift ((intLattice ι).relIndex (fracMult σ α ℓ)) v₀ j|
          ≤ ((intLattice ι).relIndex (fracMult σ α ℓ) : ℝ) *
            (|u.2.1 j| + |shift ((intLattice ι).relIndex (fracMult σ α ℓ)) v₀ j|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) hR0.le
        _ ≤ ((intLattice ι).relIndex (fracMult σ α ℓ) : ℝ) *
            (P.L / (2 * A j) + 1 / (2 * ((intLattice ι).relIndex (fracMult σ α ℓ) : ℝ))) := by
            gcongr
        _ = ((intLattice ι).relIndex (fracMult σ α ℓ) : ℝ) * P.L / (2 * A j) + 1 / 2 := by
            field_simp
        _ = P.N * P.L / (2 * A j) + 1 / 2 := by rw [hNdef]
    have hyb := fun j ↦ hP.y_bound hA hA53 hA600 hb hkI j
    have hbp : binomPart b j₀ (kInt (h𝓛 u.2.1 u.2.2) hN) m =
        ∏ j : J, (mBinom ℚ (m j)).eval
          (((b j₀ * kInt (h𝓛 u.2.1 u.2.2) hN j - b j * kInt (h𝓛 u.2.1 u.2.2) hN j₀ : ℤ)) : ℚ) := by
      rw [binomPart, ← prod_coe_sort]
    have hmJ : m j₀ + ∑ j : J, m j ≤ P.M0 := by
      rw [sum_coe_sort ((univ : Finset ι).erase j₀) m, add_comm, sum_erase_add _ _ (mem_univ j₀)]
      exact hm
    have hcardJ : (Fintype.card J : ℝ) = (P.n : ℝ) - 1 := by
      rw [Fintype.card_coe, card_erase_of_mem (mem_univ _), card_univ, hn]
      have : 1 ≤ Fintype.card ι := by have := hP.hn; omega
      push_cast [this]; ring
    have hyJ : ∑ j : J, |((b j₀ * kInt (h𝓛 u.2.1 u.2.2) hN j -
        b j * kInt (h𝓛 u.2.1 u.2.2) hN j₀ : ℤ) : ℝ)| ≤
        ((P.n : ℝ) - 1) * (P.Wq * P.L * (1 + 1 / 600)) := by
      calc _ ≤ ∑ _j : J, P.Wq * P.L * (1 + 1 / 600) := sum_le_sum fun j _ ↦ hyb j
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, hcardJ]
    have hB1 := hP.binom_bound hH (m j₀) (fun j : J ↦ m j) hmJ
      (fun j : J ↦ b j₀ * kInt (h𝓛 u.2.1 u.2.2) hN j - b j * kInt (h𝓛 u.2.1 u.2.2) hN j₀) hyJ
    have hbabs : (d0 P.H hH (m j₀) P.L0 : ℝ) *
        |((binomPart b j₀ (kInt (h𝓛 u.2.1 u.2.2) hN) m : ℚ) : ℝ)| ≤ 0.01 * exp P.G := by
      rw [hbp]; push_cast at hB1 ⊢; exact hB1
    -- combine
    have hq : P.qw u = exp (P.C0N * ((P.L0 : ℝ) - (u.1 : ℕ))) := rfl
    have hh0 : 0 ≤ |(((Polynomial.hasseDeriv (m j₀) (genBinom ℚ P.H u.1)).eval
        ((2 ^ P.S * x : ℤ) : ℚ) : ℚ) : ℝ)| * P.qw u := mul_nonneg (abs_nonneg _) (hqw u)
    calc |(kU u : ℝ)| * P.qw u
        = (|(((Polynomial.hasseDeriv (m j₀) (genBinom ℚ P.H u.1)).eval
            ((2 ^ P.S * x : ℤ) : ℚ) : ℚ) : ℝ)| * P.qw u) *
          ((d0 P.H hH (m j₀) P.L0 : ℝ) *
            |((binomPart b j₀ (kInt (h𝓛 u.2.1 u.2.2) hN) m : ℚ) : ℝ)|) := by
          rw [hk, abs_mul, hpp]; ring
      _ ≤ (1.6 * exp (0.4 * y) * exp P.G) * (0.01 * exp P.G) := by
          rw [hq] at hh0 ⊢
          exact mul_le_mul hP1 hbabs (by positivity) (by positivity)
  -- assemble
  have hM0 : 0 ≤ ⨆ u, |(kU u : ℝ)| * P.qw u :=
    (mul_nonneg (abs_nonneg _) (hqw (Classical.arbitrary _))).trans
      (Finite.le_ciSup_of_le (Classical.arbitrary _) le_rfl)
  calc wLen P.qw (fun u ↦ (kU u : K) * δ u) ^ (1 / P.D)
      ≤ mulHeight δ ^ (1 / P.D) *
          (√(Fintype.card (Fin (P.L0 + 1) × {l // l ∈ 𝓛}) : ℝ) * ⨆ u, |(kU u : ℝ)| * P.qw u) := h1
    _ ≤ exp (P.n * |(x : ℝ)| * P.L / P.D) *
          (exp ((2 * P.n - 1) * y / 2) * ((1.6 * exp (0.4 * y) * exp P.G) * (0.01 * exp P.G))) := by
        gcongr
    _ = 0.016 * (exp (P.n * |(x : ℝ)| * P.L / P.D) * exp ((2 * P.n - 1) * y / 2) *
          exp (0.4 * y) * exp P.G * exp P.G) := by ring
    _ = 0.016 * exp (P.n * |(x : ℝ)| * P.L / P.D + (2 * P.n - 1) * y / 2 + 0.4 * y + P.G + P.G) := by
        rw [exp_add, exp_add, exp_add, exp_add]
    _ ≤ 0.02 * exp (P.L * P.n * |(x : ℝ)| / P.D + 2 * P.G + P.n * P.e1 * P.G) := by
        have hle : P.n * |(x : ℝ)| * P.L / P.D + (2 * P.n - 1) * y / 2 + 0.4 * y + P.G + P.G ≤
            P.L * P.n * |(x : ℝ)| / P.D + 2 * P.G + P.n * P.e1 * P.G := by
          have e : P.n * |(x : ℝ)| * P.L / P.D = P.L * P.n * |(x : ℝ)| / P.D := by ring
          rw [e, hy]
          have : 0 ≤ P.e1 * P.G := by positivity
          nlinarith
        have := exp_le_exp.mpr hle
        have := exp_pos (P.n * |(x : ℝ)| * P.L / P.D + (2 * P.n - 1) * y / 2 + 0.4 * y + P.G + P.G)
        nlinarith

end MData

end Matveev
