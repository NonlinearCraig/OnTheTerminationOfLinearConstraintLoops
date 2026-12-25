module

public import Matveev.ParamNumerics
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The parameters of [M] §§11–12

Blueprint M6c2c. The data `n, κ, D, N, B, Ω` (`MData`) determine the parameters of [M] §12:

* `C₀ = C₀(N) = ln(e^{4.4n+7} n^{5.5} N D² ln(eD))`, `W₀ = W₀(N) = ln(1.5 e B N D ln(eD))`;
* `γ = C₀(1)W₀(1)N/(C₀(N)W₀(N))`, `ω = (γ/N) D Ω`, `G = C₀W₀ξω`, `c₁ = 2(n + 1)(1 + ε₀)`;
* `S = ⌈log₂(0.5e^{−3}n²ξND ln(eD))⌉`, `L = C₀ξω/c₁`, `L₀ = [W₀ξω]`,
  `H = [0.96 ln(1.5BND ln(eD))]`;
* the continuation scheme of §11: `M₀ = [C₀ξω]`, `T_s = [2^{−s}C₀ξω/c₁]`,
  `M_{s+1} = M_s − (n + 1)T_s`, `M_{s,ν} = M_s − νT_s`, `X_s = ⌈2DG/(T_s + 1)⌉`, the point sets
  `𝒳_{s,ν}` (11.4) and `R_{s,ν} = 2^s η |𝒳_{s,ν}|(T_s + 1)/L`.

Here `C0 n D`, `W0 B D` (of the main theorem) are `C₀(1)`, `W₀(1)`.

The hypotheses (`MData.Valid`) are `n ≥ 2`, `κ ∈ {1, 2}`, `D, N, B ≥ 1`, `Ω > 0`, [M] (5.1)
[M] (6.3) (`W₀(1) ≥ 2.25n + 1.5 ln n + 13 + 2 ln D`) and [M] (6.2)
(`B ≥ 1.98C(n)C₀D/(nξ₀(n − 1))`, used in §15). Under them we prove the estimates of
§§11–12:

* `G = C₀(1)W₀(1)ξDΩ` (`G_eq`), `1 ≤ γ ≤ N`;
* `ε₁ξω min{C₀, W₀} ≥ 1` (from (5.1)), `W₀ > C₀/2`, `2c₁W₀ε₂ ≥ 1` (from (6.3));
* **(11.1)** `M_{s+1} = M_s − (n + 1)T_s` (`M_succ`); `T_s = [2^{−s}C₀ξω/c₁]` (`T_eq`);
* **(11.2)** `M_{s,n} ≥ ε₀C₀ξω/(1 + ε₀)` for every `s` (`Mnu_ge`, with `+ n` to spare). [M]
  prints the chain `C₀ξω + T_S − 1 − Σ* …`; we use `Σ_{t≤s} [m/2^t] ≤ 2m − 1`;
* **(11.5)** `2^{ν+2}DG ≤ |𝒳_{s,ν}|(T_s + 1) ≤ 2^ν(4DG + 3T_s + 3)` (`eq115`);
* `0.5e^{−3}n²ξND ln(eD) ≤ 2^S < e^{−3}n²ξND ln(eD)` (`le_two_pow_S`, `two_pow_S_lt`).

We take `T_s = [C₀ξω/c₁] / 2^s` (natural division); `T_eq` shows that it is [M]'s
`[2^{−s}C₀ξω/c₁]`.
-/

@[expose] public section

open Real Finset

namespace Matveev

/-- The data of [M] §12: the number of logarithms `n`, `κ`, the degree `D`, the index
`N = [𝓜ₙ : ℤⁿ]`, `B` and `Ω = A₁ ⋯ Aₙ`. -/
structure MData where
  n : ℕ
  κ : ℕ
  D : ℝ
  N : ℕ
  B : ℝ
  Ω : ℝ

namespace MData

variable (P : MData)

/-- The hypotheses of [M] §12 (see the module docstring). -/
structure Valid : Prop where
  hn : 2 ≤ P.n
  hκ : P.κ = 1 ∨ P.κ = 2
  hD : 1 ≤ P.D
  hN : 1 ≤ P.N
  hB : 1 ≤ P.B
  hΩ : 0 < P.Ω
  h51 : 1 < P.Ω * xi0 P.n P.κ * (P.D / P.N) * log (exp (4 + P.n) * P.D)
  h63 : 2.25 * (P.n : ℝ) + 1.5 * log P.n + 13 + 2 * log P.D ≤ W0 P.B P.D
  h62 : 1.98 * Cn P.n P.κ * C0 P.n P.D * P.D / (P.n * xi0 (P.n - 1) P.κ) ≤ P.B

noncomputable def eta : ℝ := etaP P.n P.κ
noncomputable def xi : ℝ := xiP P.n P.κ
noncomputable def e0 : ℝ := eps0 P.n P.κ
noncomputable def e1 : ℝ := eps1 P.n P.κ
noncomputable def e2 : ℝ := eps2 P.n

/-- `C₀(N) = ln(e^{4.4n+7} n^{5.5} N D² ln(eD))`. -/
noncomputable def C0N : ℝ :=
  log (exp (4.4 * P.n + 7) * (P.n : ℝ) ^ (5.5 : ℝ) * P.N * P.D ^ 2 * log (exp 1 * P.D))

/-- `W₀(N) = ln(1.5 e B N D ln(eD))`. -/
noncomputable def W0N : ℝ := log (1.5 * exp 1 * P.B * P.N * P.D * log (exp 1 * P.D))

/-- `γ = C₀(1)W₀(1)N/(C₀(N)W₀(N))`. -/
noncomputable def gam : ℝ := C0 P.n P.D * W0 P.B P.D * P.N / (P.C0N * P.W0N)

/-- `ω = (γ/N) D Ω`. -/
noncomputable def om : ℝ := P.gam / P.N * P.D * P.Ω

/-- `G = C₀W₀ξω`. -/
noncomputable def G : ℝ := P.C0N * P.W0N * P.xi * P.om

/-- `C₀ξω`. -/
noncomputable def mu : ℝ := P.C0N * P.xi * P.om

/-- `c₁ = 2(n + 1)(1 + ε₀)`. -/
noncomputable def c1 : ℝ := 2 * ((P.n : ℝ) + 1) * (1 + P.e0)

/-- The argument `0.5e^{−3}n²ξND ln(eD)` of `S`. -/
noncomputable def Sarg : ℝ := 0.5 * exp (-3) * (P.n : ℝ) ^ 2 * P.xi * P.N * P.D * log (exp 1 * P.D)

/-- `S = ⌈log₂(0.5e^{−3}n²ξND ln(eD))⌉`. -/
noncomputable def S : ℕ := ⌈logb 2 P.Sarg⌉₊

/-- `M₀ = [C₀ξω]`. -/
noncomputable def M0 : ℕ := ⌊P.mu⌋₊

/-- `T_s = [2^{−s}C₀ξω/c₁]`, written `[C₀ξω/c₁] / 2^s` (see `T_eq`). -/
noncomputable def T (s : ℕ) : ℕ := ⌊P.mu / P.c1⌋₊ / 2 ^ s

/-- `M_s = M₀ − (n + 1)(T₀ + ⋯ + T_{s−1})` (11.1). -/
noncomputable def M (s : ℕ) : ℤ := P.M0 - ((P.n : ℤ) + 1) * ∑ t ∈ range s, (P.T t : ℤ)

/-- `M_{s,ν} = M_s − νT_s` (11.1). -/
noncomputable def Mnu (s ν : ℕ) : ℤ := P.M s - ν * P.T s

/-- `X_s = ⌈2DG/(T_s + 1)⌉` (11.3). -/
noncomputable def X (s : ℕ) : ℕ := ⌈2 * P.D * P.G / ((P.T s : ℝ) + 1)⌉₊

/-- The point sets `𝒳_{s,ν}` (11.4): `𝒳_{0,0} = {0, ±1, …, ±X₀}`,
`𝒳_{s,0} = {±1, ±3, …, ±(2X_s − 1)}` (`s > 0`), `𝒳_{s,ν} = {0, ±1, …, ±2^ν X_s}` (`ν ≥ 1`). -/
noncomputable def Xset (s ν : ℕ) : Finset ℤ :=
  if ν = 0 then
    (if s = 0 then Icc (-(P.X 0 : ℤ)) (P.X 0)
      else (Icc (-(P.X s : ℤ)) ((P.X s : ℤ) - 1)).image fun k ↦ 2 * k + 1)
  else Icc (-(2 ^ ν * (P.X s : ℤ))) (2 ^ ν * (P.X s : ℤ))

/-- `L = C₀ξω/c₁`. -/
noncomputable def L : ℝ := P.mu / P.c1

/-- `L₀ = [W₀ξω]`. -/
noncomputable def L0 : ℕ := ⌊P.W0N * P.xi * P.om⌋₊

/-- `H = [0.96 ln(1.5BND ln(eD))]`. -/
noncomputable def H : ℕ := ⌊0.96 * log (1.5 * P.B * P.N * P.D * log (exp 1 * P.D))⌋₊

/-- `R_{s,ν} = 2^s η |𝒳_{s,ν}|(T_s + 1)/L`. -/
noncomputable def R (s ν : ℕ) : ℝ := 2 ^ s * P.eta * (P.Xset s ν).card * ((P.T s : ℝ) + 1) / P.L

/-! ### Basic facts -/

variable {P}

lemma Valid.n_ge (hP : P.Valid) : (2 : ℝ) ≤ P.n := by exact_mod_cast hP.hn

lemma Valid.N_ge (hP : P.Valid) : (1 : ℝ) ≤ P.N := by exact_mod_cast hP.hN

lemma Valid.logD (hP : P.Valid) : 0 ≤ log P.D := log_nonneg hP.hD

lemma Valid.logN (hP : P.Valid) : 0 ≤ log (P.N : ℝ) := log_nonneg hP.N_ge

lemma Valid.logn (hP : P.Valid) : 0 ≤ log (P.n : ℝ) := log_nonneg (by linarith [hP.n_ge])

lemma Valid.logeD (hP : P.Valid) : 1 ≤ log (exp 1 * P.D) := by
  rw [log_mul (exp_pos 1).ne' (by linarith [hP.hD]), log_exp]; linarith [hP.logD]

lemma Valid.C0_ge (hP : P.Valid) : 4.4 * (P.n : ℝ) + 7 + 2 * log P.D ≤ C0 P.n P.D := by
  rw [C0_eq P.n (by have := hP.hn; omega) hP.hD]
  have := hP.logn
  have := log_nonneg (show (1 : ℝ) ≤ 1 + log P.D by linarith [hP.logD])
  linarith

lemma Valid.W0_ge (hP : P.Valid) : 2.25 * (P.n : ℝ) + 13 ≤ W0 P.B P.D := by
  have := hP.h63; have := hP.logn; have := hP.logD; linarith

lemma Valid.xi_pos (hP : P.Valid) : 0 < P.xi := xiP_pos _ _ (by have := hP.hn; omega)

lemma Valid.e0_pos (hP : P.Valid) : 0 < P.e0 := eps0_pos _ _ (by have := hP.hn; omega)

lemma Valid.e1_pos (hP : P.Valid) : 0 < P.e1 := eps1_pos _ _ (by have := hP.hn; omega) hP.hκ

lemma Valid.e2_pos (hP : P.Valid) : 0 < P.e2 := eps2_pos _ (by have := hP.hn; omega)

lemma Valid.c1_pos (hP : P.Valid) : 0 < P.c1 := by
  have := hP.e0_pos; have := hP.n_ge; unfold c1; positivity

/-- `C₀(N) = C₀(1) + ln N`. -/
lemma Valid.C0N_eq (hP : P.Valid) : P.C0N = C0 P.n P.D + log P.N := by
  have hn0 : (0 : ℝ) < P.n := by linarith [hP.n_ge]
  have hD0 : 0 < P.D := by linarith [hP.hD]
  have hL := hP.logeD
  have hin : 0 < exp (4.4 * P.n + 7) * (P.n : ℝ) ^ (5.5 : ℝ) * P.D ^ 2 * log (exp 1 * P.D) := by
    have := rpow_pos_of_pos hn0 (5.5 : ℝ); have := exp_pos (4.4 * (P.n : ℝ) + 7); positivity
  have e : exp (4.4 * P.n + 7) * (P.n : ℝ) ^ (5.5 : ℝ) * P.N * P.D ^ 2 * log (exp 1 * P.D) =
      exp (4.4 * P.n + 7) * (P.n : ℝ) ^ (5.5 : ℝ) * P.D ^ 2 * log (exp 1 * P.D) * P.N := by ring
  rw [C0N, e, log_mul hin.ne' (by linarith [hP.N_ge]), C0]

/-- `W₀(N) = W₀(1) + ln N`. -/
lemma Valid.W0N_eq (hP : P.Valid) : P.W0N = W0 P.B P.D + log P.N := by
  have hin := W0_inner_pos (by linarith [hP.hB]) hP.hD
  have e : 1.5 * exp 1 * P.B * P.N * P.D * log (exp 1 * P.D) =
      1.5 * exp 1 * P.B * P.D * log (exp 1 * P.D) * P.N := by ring
  rw [W0N, e, log_mul hin.ne' (by linarith [hP.N_ge]), W0]

lemma Valid.C0_le (hP : P.Valid) : C0 P.n P.D ≤ P.C0N := by
  rw [hP.C0N_eq]; linarith [hP.logN]

lemma Valid.W0_le (hP : P.Valid) : W0 P.B P.D ≤ P.W0N := by
  rw [hP.W0N_eq]; linarith [hP.logN]

lemma Valid.C0_pos (hP : P.Valid) : 0 < C0 P.n P.D := by
  have := hP.C0_ge; have := hP.logD; have := hP.n_ge; linarith

lemma Valid.W0_pos (hP : P.Valid) : 0 < W0 P.B P.D := by
  have := hP.W0_ge; have := hP.n_ge; linarith

lemma Valid.C0N_pos (hP : P.Valid) : 0 < P.C0N := lt_of_lt_of_le hP.C0_pos hP.C0_le

lemma Valid.W0N_pos (hP : P.Valid) : 0 < P.W0N := lt_of_lt_of_le hP.W0_pos hP.W0_le

/-- `γ ≤ N`. -/
lemma Valid.gam_le (hP : P.Valid) : P.gam ≤ P.N := by
  have h1 := hP.C0_le; have h2 := hP.W0_le
  have := hP.C0_pos; have := hP.W0_pos; have hN := hP.N_ge
  have hp : 0 < P.C0N * P.W0N := mul_pos hP.C0N_pos hP.W0N_pos
  rw [gam, div_le_iff₀ hp]
  have : C0 P.n P.D * W0 P.B P.D ≤ P.C0N * P.W0N := mul_le_mul h1 h2 (by linarith) (by linarith)
  nlinarith

/-- `γ ≥ 1`: `(a + t)(b + t) ≤ ab(1 + t/2)² ≤ ab e^t` for `a, b ≥ 2`, `t = ln N ≥ 0`. -/
lemma Valid.one_le_gam (hP : P.Valid) : 1 ≤ P.gam := by
  have ha : 2 ≤ C0 P.n P.D := by have := hP.C0_ge; have := hP.logD; have := hP.n_ge; linarith
  have hb : 2 ≤ W0 P.B P.D := by have := hP.W0_ge; have := hP.n_ge; linarith
  have ht := hP.logN
  set a := C0 P.n P.D
  set b := W0 P.B P.D
  set t := log (P.N : ℝ) with htdef
  have hp : 0 < P.C0N * P.W0N := mul_pos hP.C0N_pos hP.W0N_pos
  rw [gam, le_div_iff₀ hp, one_mul, hP.C0N_eq, hP.W0N_eq]
  have h1 : a + t ≤ a * (1 + t / 2) := by nlinarith
  have h2 : b + t ≤ b * (1 + t / 2) := by nlinarith
  have h3 : (1 + t / 2) ^ 2 ≤ P.N := by
    have h := add_one_le_exp (t / 2)
    have e : exp (t / 2) ^ 2 = P.N := by
      rw [← exp_natCast_mul, htdef]; push_cast
      rw [show (2 : ℝ) * (log P.N / 2) = log P.N by ring, exp_log (by linarith [hP.N_ge])]
    rw [← e]; gcongr; linarith
  calc (a + t) * (b + t) ≤ (a * (1 + t / 2)) * (b * (1 + t / 2)) :=
        mul_le_mul h1 h2 (by linarith) (by nlinarith)
    _ = a * b * (1 + t / 2) ^ 2 := by ring
    _ ≤ a * b * P.N := by gcongr

lemma Valid.om_pos (hP : P.Valid) : 0 < P.om := by
  have := hP.one_le_gam; have := hP.N_ge; have := hP.hD; have := hP.hΩ
  unfold om; positivity

lemma Valid.mu_pos (hP : P.Valid) : 0 < P.mu := by
  have := hP.C0N_pos; have := hP.xi_pos; have := hP.om_pos; unfold mu; positivity

lemma Valid.G_pos (hP : P.Valid) : 0 < P.G := by
  have := hP.C0N_pos; have := hP.W0N_pos; have := hP.xi_pos; have := hP.om_pos
  unfold G; positivity

/-- `G = C₀(1)W₀(1)ξDΩ`: `G` does not depend on `N`. -/
lemma Valid.G_eq (hP : P.Valid) : P.G = C0 P.n P.D * W0 P.B P.D * P.xi * P.D * P.Ω := by
  have := hP.C0N_pos.ne'; have := hP.W0N_pos.ne'
  have : (P.N : ℝ) ≠ 0 := by linarith [hP.N_ge]
  unfold G om gam
  field_simp

/-- `ε₁ξ = ξ₀(n)/2`. -/
lemma Valid.e1_mul_xi (hP : P.Valid) : P.e1 * P.xi = xi0 P.n P.κ / 2 := by
  have : xiP P.n P.κ ≠ 0 := hP.xi_pos.ne'
  unfold e1 xi eps1; field_simp

/-- `ε₁ξωW ≥ 1` whenever `W ≥ 2(4 + n + ln D)`, by [M] (5.1). -/
lemma Valid.one_le_e1_mul (hP : P.Valid) {W : ℝ}
    (hW : 2 * (4 + (P.n : ℝ) + log P.D) ≤ W) : 1 ≤ P.e1 * P.xi * P.om * W := by
  have h51 := hP.h51
  have hD0 : 0 < P.D := by linarith [hP.hD]
  have hlam : log (exp (4 + P.n) * P.D) = 4 + P.n + log P.D := by
    rw [log_mul (exp_pos _).ne' hD0.ne', log_exp]
  rw [hlam] at h51
  have hl0 : 0 < 4 + (P.n : ℝ) + log P.D := by have := hP.logD; have := hP.n_ge; linarith
  have hN0 : (0 : ℝ) < P.N := by linarith [hP.N_ge]
  have hg := hP.one_le_gam
  have e : P.e1 * P.xi * P.om * W =
      (P.Ω * xi0 P.n P.κ * (P.D / P.N)) * (P.gam * W / 2) := by
    rw [hP.e1_mul_xi]; unfold om; field_simp
  rw [e]
  have hA : 0 ≤ P.Ω * xi0 P.n P.κ * (P.D / P.N) := by
    have := hP.hΩ; have := xi0_pos P.n P.κ hP.hκ; positivity
  have hB : 4 + (P.n : ℝ) + log P.D ≤ P.gam * W / 2 := by nlinarith
  exact (h51.trans_le (mul_le_mul_of_nonneg_left hB hA)).le

/-- `ε₁ξωC₀ ≥ 1` ([M] §12, by (5.1)). -/
lemma Valid.one_le_e1_C0N (hP : P.Valid) : 1 ≤ P.e1 * P.xi * P.om * P.C0N := by
  refine hP.one_le_e1_mul ?_
  have := hP.C0_ge; have := hP.C0_le; have := hP.n_ge; linarith

/-- `ε₁ξωW₀ ≥ 1` ([M] §12, by (5.1)). -/
lemma Valid.one_le_e1_W0N (hP : P.Valid) : 1 ≤ P.e1 * P.xi * P.om * P.W0N := by
  refine hP.one_le_e1_mul ?_
  have := hP.h63; have := hP.W0_le; have := hP.n_ge; have := hP.logn; linarith

/-- `W₀ > C₀/2` ([M] §12, from (6.3)). -/
lemma Valid.half_C0N_lt (hP : P.Valid) : P.C0N / 2 < P.W0N := by
  rw [hP.C0N_eq, hP.W0N_eq, C0_eq P.n (by have := hP.hn; omega) hP.hD]
  have h63 := hP.h63
  have hN := hP.logN
  have hlD := hP.logD
  have hl1 : log (1 + log P.D) ≤ log P.D := by
    have := log_le_sub_one_of_pos (show 0 < 1 + log P.D by linarith); linarith
  -- `1.25 ln n ≤ 0.05n + 3.75`
  have hn0 : (0 : ℝ) < P.n := by linarith [hP.n_ge]
  have hln : log (P.n : ℝ) ≤ P.n / 25 + 3 := by
    have h25 : log (25 : ℝ) < 4 := by
      rw [log_lt_iff_lt_exp (by norm_num)]
      have : exp 4 = exp 1 ^ 4 := by rw [← exp_natCast_mul]; norm_num
      rw [this]
      have h1 : (2.7 : ℝ) ^ 4 ≤ exp 1 ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 4
      norm_num at h1; linarith
    have e : (P.n : ℝ) = 25 * (P.n / 25) := by ring
    have h := log_le_sub_one_of_pos (show (0 : ℝ) < P.n / 25 by positivity)
    rw [e, log_mul (by norm_num) (by positivity)]
    linarith
  linarith

/-- `2c₁W₀ε₂ ≥ 1` ([M] §12). -/
lemma Valid.one_le_c1_W0N_e2 (hP : P.Valid) : 1 ≤ 2 * P.c1 * P.W0N * P.e2 := by
  have hW : 2.25 * (P.n : ℝ) + 1.5 * log P.n + 13 ≤ P.W0N := by
    have := hP.h63; have := hP.W0_le; have := hP.logD; linarith
  have hn := hP.n_ge
  have hQ : 0 < 2.25 * (P.n : ℝ) + 1.5 * log P.n + 13 := by have := hP.logn; linarith
  have hc : 2 * ((P.n : ℝ) + 1) ≤ P.c1 := by
    have := hP.e0_pos; unfold c1; nlinarith
  have he2 : P.e2 * (4 * ((P.n : ℝ) + 1) * (2.25 * P.n + 1.5 * log P.n + 13)) = 1 := by
    unfold e2 eps2; field_simp
  have h20 := hP.e2_pos
  have := hP.c1_pos
  calc (1 : ℝ) = P.e2 * (4 * ((P.n : ℝ) + 1) * (2.25 * P.n + 1.5 * log P.n + 13)) := he2.symm
    _ = 2 * (2 * ((P.n : ℝ) + 1)) * (2.25 * P.n + 1.5 * log P.n + 13) * P.e2 := by ring
    _ ≤ 2 * P.c1 * P.W0N * P.e2 := by gcongr

/-- `c₁ ≤ C₀ξω` (so `T₀ ≥ 1`): `C₀ξω ≥ 1/ε₁`, much larger than `c₁`. -/
lemma Valid.c1_le_mu (hP : P.Valid) : P.c1 ≤ P.mu := by
  have h1 := hP.one_le_e1_C0N
  have hd := eps1_decay P.n P.κ hP.hn hP.hκ
  have he0 := eps0_le P.n P.κ hP.hn hP.hκ
  have hn := hP.n_ge
  have h10 := hP.e1_pos
  have hmu := hP.mu_pos
  have hc1e : P.c1 * P.e1 ≤ 1 := by
    have : ((P.n : ℝ) + 1) * P.e1 ≤ 0.012 := by
      have hp : 1 ≤ (P.n : ℝ) * (P.n + 3) := by nlinarith
      have : ((P.n : ℝ) + 1) * P.e1 * 1 ≤ ((P.n : ℝ) + 1) * P.e1 * ((P.n : ℝ) * (P.n + 3)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      unfold e1 at this ⊢; nlinarith
    unfold c1
    have : (0 : ℝ) < 1 + P.e0 := by linarith [hP.e0_pos]
    unfold e0 at *
    nlinarith
  have e : P.e1 * P.xi * P.om * P.C0N = P.e1 * P.mu := by unfold mu; ring
  rw [e] at h1
  nlinarith [hP.c1_pos]

/-! ### The continuation scheme (§11) -/

/-- **[M] (11.1)**: `M_{s+1} = M_s − (n + 1)T_s`. -/
lemma M_succ (s : ℕ) : P.M (s + 1) = P.M s - ((P.n : ℤ) + 1) * P.T s := by
  unfold M; rw [sum_range_succ]; ring

lemma M_zero : P.M 0 = P.M0 := by simp [M]

/-- `T_s = [2^{−s}C₀ξω/c₁]`. -/
lemma T_eq (s : ℕ) : P.T s = ⌊((2 : ℝ) ^ s)⁻¹ * P.mu / P.c1⌋₊ := by
  have e : ((2 : ℝ) ^ s)⁻¹ * P.mu / P.c1 = P.mu / P.c1 / ((2 ^ s : ℕ) : ℝ) := by
    push_cast; ring
  rw [e, Nat.floor_div_natCast]; rfl

lemma Valid.T_le (hP : P.Valid) (s : ℕ) : (P.T s : ℝ) ≤ ((2 : ℝ) ^ s)⁻¹ * P.mu / P.c1 := by
  rw [T_eq]
  exact Nat.floor_le (by have := hP.mu_pos; have := hP.c1_pos; positivity)

lemma lt_T_add_one (s : ℕ) : ((2 : ℝ) ^ s)⁻¹ * P.mu / P.c1 < P.T s + 1 := by
  rw [T_eq]; exact Nat.lt_floor_add_one _

/-- `Σ_{t ≤ s} [m/2^t] + 1 ≤ 2m` for `m ≥ 1`. -/
lemma sum_div_two_pow_add_one_le (s : ℕ) :
    ∀ m : ℕ, 1 ≤ m → ∑ t ∈ range (s + 1), m / 2 ^ t + 1 ≤ 2 * m := by
  induction s with
  | zero => intro m hm; simp; omega
  | succ s ih =>
    intro m hm
    rw [sum_range_succ']
    simp only [pow_zero, Nat.div_one]
    have e : ∑ t ∈ range (s + 1), m / 2 ^ (t + 1) = ∑ t ∈ range (s + 1), m / 2 / 2 ^ t := by
      refine sum_congr rfl fun t _ ↦ ?_
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [e]
    rcases Nat.lt_or_ge (m / 2) 1 with h | h
    · have h0 : m / 2 = 0 := by omega
      simp only [h0, Nat.zero_div, sum_const_zero]; omega
    · have := ih (m / 2) h
      omega

/-- **[M] (11.2)**: `M_{s,n} ≥ ε₀C₀ξω/(1 + ε₀)` (here with `+ n`), for every `s`. -/
theorem Valid.Mnu_ge (hP : P.Valid) (s : ℕ) :
    P.e0 * P.mu / (1 + P.e0) + P.n ≤ (P.Mnu s P.n : ℝ) := by
  have hmu := hP.c1_le_mu
  have hc1 := hP.c1_pos
  have he0 := hP.e0_pos
  set m := ⌊P.mu / P.c1⌋₊ with hm
  have hm1 : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hc1]; linarith)
  have hsum : (∑ t ∈ range (s + 1), (P.T t : ℝ)) + 1 ≤ 2 * m := by
    have : (∑ t ∈ range (s + 1), P.T t) + 1 ≤ 2 * m := sum_div_two_pow_add_one_le s m hm1
    exact_mod_cast this
  have hmle : (m : ℝ) ≤ P.mu / P.c1 := Nat.floor_le (by have := hP.mu_pos; positivity)
  have hM0 : P.mu - 1 ≤ (P.M0 : ℝ) := by
    have := Nat.lt_floor_add_one P.mu; unfold M0; linarith
  have hMnu : (P.Mnu s P.n : ℝ) =
      P.M0 - ((P.n : ℝ) + 1) * ∑ t ∈ range (s + 1), (P.T t : ℝ) + P.T s := by
    unfold Mnu M; push_cast; rw [sum_range_succ]; ring
  have hc1eq : ((P.n : ℝ) + 1) * (2 * (P.mu / P.c1)) = P.mu / (1 + P.e0) := by
    unfold c1; field_simp
  have he0eq : P.e0 * P.mu / (1 + P.e0) = P.mu - P.mu / (1 + P.e0) := by
    field_simp; ring
  have hT0 : (0 : ℝ) ≤ P.T s := Nat.cast_nonneg _
  have hn1 : (0 : ℝ) ≤ P.n + 1 := by positivity
  have h1 : ((P.n : ℝ) + 1) * ∑ t ∈ range (s + 1), (P.T t : ℝ) ≤
      P.mu / (1 + P.e0) - ((P.n : ℝ) + 1) := by
    calc ((P.n : ℝ) + 1) * ∑ t ∈ range (s + 1), (P.T t : ℝ)
        ≤ ((P.n : ℝ) + 1) * (2 * (P.mu / P.c1) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hn1
      _ = ((P.n : ℝ) + 1) * (2 * (P.mu / P.c1)) - ((P.n : ℝ) + 1) := by ring
      _ = _ := by rw [hc1eq]
  rw [hMnu, he0eq]
  linarith

/-- `M_{s,ν}` decreases in `ν`. -/
lemma Mnu_anti (s : ℕ) {ν ν' : ℕ} (h : ν ≤ ν') : P.Mnu s ν' ≤ P.Mnu s ν := by
  unfold Mnu
  have : (ν : ℤ) * P.T s ≤ ν' * P.T s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
  linarith

lemma X_mul_ge (s : ℕ) : 2 * P.D * P.G ≤ P.X s * ((P.T s : ℝ) + 1) := by
  have hT : (0 : ℝ) < P.T s + 1 := by positivity
  have h := Nat.le_ceil (2 * P.D * P.G / ((P.T s : ℝ) + 1))
  rw [div_le_iff₀ hT] at h
  exact h

lemma Valid.X_mul_le (hP : P.Valid) (s : ℕ) :
    P.X s * ((P.T s : ℝ) + 1) ≤ 2 * P.D * P.G + P.T s + 1 := by
  have hT : (0 : ℝ) < P.T s + 1 := by positivity
  have h0 : 0 ≤ 2 * P.D * P.G / ((P.T s : ℝ) + 1) := by
    have := hP.G_pos; have := hP.hD; positivity
  have h := Nat.ceil_lt_add_one h0
  have : (P.X s : ℝ) * ((P.T s : ℝ) + 1) ≤
      (2 * P.D * P.G / ((P.T s : ℝ) + 1) + 1) * ((P.T s : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right h.le hT.le
  rw [add_mul, div_mul_cancel₀ _ hT.ne'] at this
  linarith

/-- The cardinalities of the point sets (11.4). -/
lemma card_Xset (s ν : ℕ) :
    ((P.Xset s ν).card : ℝ) =
      if ν = 0 then (if s = 0 then 2 * (P.X 0 : ℝ) + 1 else 2 * P.X s)
      else 2 ^ (ν + 1) * (P.X s : ℝ) + 1 := by
  unfold Xset
  split_ifs with h1 h2
  · subst h2; rw [Int.card_Icc]
    have : (P.X 0 : ℤ) + 1 - -(P.X 0 : ℤ) = ((2 * P.X 0 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]; push_cast; ring
  · rw [card_image_of_injective _ (fun a b h ↦ by simpa using h), Int.card_Icc]
    have : (P.X s : ℤ) - 1 + 1 - -(P.X s : ℤ) = ((2 * P.X s : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]; push_cast; ring
  · rw [Int.card_Icc]
    have : 2 ^ ν * (P.X s : ℤ) + 1 - -(2 ^ ν * (P.X s : ℤ)) =
        ((2 ^ (ν + 1) * P.X s + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [this, Int.toNat_natCast]; push_cast; ring

/-- **[M] (11.5)**: `2^{ν+2}DG ≤ |𝒳_{s,ν}|(T_s + 1) ≤ 2^ν(4DG + 3T_s + 3)`. -/
theorem Valid.eq115 (hP : P.Valid) (s ν : ℕ) :
    2 ^ (ν + 2) * P.D * P.G ≤ (P.Xset s ν).card * ((P.T s : ℝ) + 1) ∧
      (P.Xset s ν).card * ((P.T s : ℝ) + 1) ≤ 2 ^ ν * (4 * P.D * P.G + 3 * P.T s + 3) := by
  have hge := X_mul_ge (P := P) s
  have hle := hP.X_mul_le s
  have h0 := X_mul_ge (P := P) 0
  have h0' := hP.X_mul_le 0
  have hT : (0 : ℝ) ≤ P.T s := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ P.T 0 := Nat.cast_nonneg _
  rw [card_Xset]
  split_ifs with h1 h2
  · subst h1; subst h2
    norm_num
    constructor <;> nlinarith
  · subst h1
    norm_num
    constructor <;> nlinarith
  · have hp : (1 : ℝ) ≤ 2 ^ ν := one_le_pow₀ (by norm_num)
    have h2ν : (0 : ℝ) ≤ 2 ^ ν := by positivity
    have k1 := mul_le_mul_of_nonneg_left hge h2ν
    have k2 := mul_le_mul_of_nonneg_left hle h2ν
    have k3 : (P.T s : ℝ) + 1 ≤ 2 ^ ν * ((P.T s : ℝ) + 1) :=
      le_mul_of_one_le_left (by positivity) hp
    rw [pow_succ, pow_succ]
    constructor <;> nlinarith

/-! ### The number `S` -/

lemma Valid.Sarg_ge (hP : P.Valid) : 1 ≤ P.Sarg := by
  have hx := xiP_ge_1e5 P.n P.κ hP.hn hP.hκ
  have hn := hP.n_ge
  have hN := hP.N_ge
  have hD := hP.hD
  have hL := hP.logeD
  have h3 : exp 3 ≤ 20.1 := by
    have e : exp 3 = exp 1 ^ 3 := by rw [← exp_natCast_mul]; norm_num
    rw [e]
    have h : exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 3
    linarith [show (2.7182818286 : ℝ) ^ 3 ≤ 20.1 by norm_num]
  have hm : exp (-3) * exp 3 = 1 := by rw [← exp_add]; norm_num
  have he : 0.049 ≤ exp (-3) := by nlinarith [exp_pos (-3), exp_pos 3]
  have h1 : 1 ≤ 0.5 * exp (-3) * P.xi := by unfold xi; nlinarith
  have hq : 1 ≤ (P.n : ℝ) ^ 2 * P.N * P.D * log (exp 1 * P.D) := by
    have : (1 : ℝ) ≤ (P.n : ℝ) ^ 2 := by nlinarith
    have a1 := one_le_mul_of_one_le_of_one_le this hN
    have a2 := one_le_mul_of_one_le_of_one_le a1 hD
    exact one_le_mul_of_one_le_of_one_le a2 hL
  have e : P.Sarg = (0.5 * exp (-3) * P.xi) * ((P.n : ℝ) ^ 2 * P.N * P.D * log (exp 1 * P.D)) := by
    unfold Sarg; ring
  rw [e]
  exact one_le_mul_of_one_le_of_one_le h1 hq

/-- `0.5e^{−3}n²ξND ln(eD) ≤ 2^S`. -/
lemma le_two_pow_S (hP : P.Valid) : P.Sarg ≤ 2 ^ P.S := by
  have hx : 0 < P.Sarg := lt_of_lt_of_le one_pos hP.Sarg_ge
  calc P.Sarg = (2 : ℝ) ^ (logb 2 P.Sarg) := (rpow_logb (by norm_num) (by norm_num) hx).symm
    _ ≤ (2 : ℝ) ^ ((P.S : ℕ) : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    _ = 2 ^ P.S := rpow_natCast 2 P.S

/-- `2^S < e^{−3}n²ξND ln(eD) = 2 · 0.5e^{−3}n²ξND ln(eD)`. -/
lemma two_pow_S_lt (hP : P.Valid) : (2 : ℝ) ^ P.S < 2 * P.Sarg := by
  have hx1 := hP.Sarg_ge
  have hx : 0 < P.Sarg := lt_of_lt_of_le one_pos hx1
  have hl : 0 ≤ logb 2 P.Sarg := logb_nonneg (by norm_num) hx1
  calc (2 : ℝ) ^ P.S = (2 : ℝ) ^ ((P.S : ℕ) : ℝ) := (rpow_natCast 2 P.S).symm
    _ < (2 : ℝ) ^ (logb 2 P.Sarg + 1) :=
        rpow_lt_rpow_of_exponent_lt (by norm_num) (Nat.ceil_lt_add_one hl)
    _ = 2 * P.Sarg := by
        rw [rpow_add (by norm_num), rpow_logb (by norm_num) (by norm_num) hx, rpow_one]; ring

end MData

end Matveev
