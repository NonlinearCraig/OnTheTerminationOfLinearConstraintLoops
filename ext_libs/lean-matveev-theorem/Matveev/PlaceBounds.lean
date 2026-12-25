module

public import Matveev.JetNodes
public import Matveev.PlaceSum

/-!
# The coefficients of `Φ_s(z, m̃)` at an integer point ([M] (15.5) for general `s`)

Blueprint M6c4e, item 6a. For `z ∈ ℤ` with `|z| ≤ R_{s,ν}` and `2^{−s}l ∈ L_s`, the rational part
of `coeffS s z m u`, `d₀Δ^{[m₀]}(2^{S−s}z, l₀, H)·Δ(Nχ̃(λ − w), m̃)`, is an integer `k_u` with
`|k_u| q_u ≤ c = 0.01e^G · 1.6e^{0.4ε₁G}e^G` (`Hyp.ratPart_le`).
-/

@[expose] public section

open Real Finset Height AdmissibleAbsValues NumberField

namespace Matveev

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

/-- The rational part of `coeffS s z m u` (for `2^{−s}l ∈ L_s`). -/
noncomputable def ratPart (A : AuxSetup K ι) (s : ℕ) (z : ℤ) (m : ι → ℕ)
    (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) (h : A.inLs s u.2) : ℚ :=
  polyPart A.P.H A.hP.one_le_H A.P.L0 (A.P.S - s) (m A.j₀) u.1 z *
    binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
      (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m

lemma coeffS_eq (A : AuxSetup K ι) (s : ℕ) (z : ℤ) (m : ι → ℕ)
    (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) (h : A.inLs s u.2) :
    A.coeffS s z m u = algebraMap ℚ K (A.ratPart s z m u h) *
      expPart A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ h z) := by
  classical
  unfold coeffS ratPart
  simp only [h, ↓reduceDIte]

lemma coeffS_of_not (A : AuxSetup K ι) (s : ℕ) (z : ℤ) (m : ι → ℕ)
    (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) (h : ¬ A.inLs s u.2) : A.coeffS s z m u = 0 := by
  classical
  unfold coeffS
  simp only [h, ↓reduceDIte]

/-- The rational part is an integer. -/
lemma ratPart_isInt (A : AuxSetup K ι) (s : ℕ) (z : ℤ) (m : ι → ℕ)
    (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) (h : A.inLs s u.2) :
    ∃ k : ℤ, A.ratPart s z m u h = k := by
  obtain ⟨k₁, hk₁⟩ := polyPart_isInt A.P.H A.hP.one_le_H A.P.L0 (A.P.S - s) (m A.j₀) u.1
    (Nat.lt_succ_iff.mp u.1.2) z
  obtain ⟨k₂, hk₂⟩ := binomPart_isInt A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
    (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m
  exact ⟨k₁ * k₂, by rw [ratPart, hk₁, hk₂]; push_cast; ring⟩

/-- **The coefficients at an integer point**: `|k_u| q_u ≤ c` for `|z| ≤ R_{s,ν}`. -/
theorem Hyp.ratPart_le (hA : A.Hyp a) {s : ℕ} {ρ : ℝ} (hρ : A.P.PolyOK s ρ)
    (z : ℤ) (hz : |(z : ℝ)| ≤ ρ) (m : ι → ℕ) (hm : ∑ j, m j ≤ A.P.M0)
    (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) (h : A.inLs s u.2) :
    |(A.ratPart s z m u h : ℝ)| * A.P.qw u ≤ A.cTerm := by
  have hq0 : 0 < A.P.qw u := exp_pos _
  -- the binomial part
  have hB := hA.binom_jet s m 0 (by simpa using hm) u.2 h le_rfl
    (by have := A.hP.n_ge; have := A.hP.L_nonneg; have := A.hP.hB
        exact mul_nonneg (by linarith) (by positivity))
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at hB
  -- the polynomial part, through `ℂ`
  have hzc : ‖(z : ℂ)‖ ≤ ρ := by rw [Complex.norm_intCast]; exact hz
  have hpoly := A.hP.poly_bound_rho A.hP.one_le_H hρ (z : ℂ) hzc (m A.j₀) u.1
    (Nat.lt_succ_iff.mp u.1.2)
  have h1 : 1 ≤ (1 + (2 : ℝ) ^ (A.P.S - s)) ^ m A.j₀ := one_le_pow₀ (by
    have : (0 : ℝ) ≤ 2 ^ (A.P.S - s) := by positivity
    linarith)
  have hcast : |(((Polynomial.hasseDeriv (m A.j₀) (genBinom ℚ A.P.H u.1)).eval
      ((2 ^ (A.P.S - s) * z : ℤ) : ℚ) : ℚ) : ℝ)| =
      ‖(Polynomial.hasseDeriv (m A.j₀) (genBinom ℂ A.P.H u.1)).eval
        ((2 : ℂ) ^ (A.P.S - s) * (z : ℂ))‖ := by
    have key : (Polynomial.hasseDeriv (m A.j₀) (genBinom ℂ A.P.H u.1)).eval
        ((2 : ℂ) ^ (A.P.S - s) * (z : ℂ)) =
        ((((Polynomial.hasseDeriv (m A.j₀) (genBinom ℚ A.P.H u.1)).eval
          ((2 ^ (A.P.S - s) * z : ℤ) : ℚ) : ℚ)) : ℂ) := by
      rw [hasse_genBinom_cast]; congr 1; push_cast; ring
    rw [key, Complex.norm_ratCast]
  set hn := ‖(Polynomial.hasseDeriv (m A.j₀) (genBinom ℂ A.P.H u.1)).eval
    ((2 : ℂ) ^ (A.P.S - s) * (z : ℂ))‖ with hhn
  have hqe : A.P.qw u = exp (A.P.C0N * ((A.P.L0 : ℝ) - (u.1 : ℕ))) := rfl
  have hP2 : hn * A.P.qw u ≤ 1.6 * exp (0.4 * (A.P.e1 * A.P.G)) * exp A.P.G := by
    rw [hqe]
    refine le_trans ?_ hpoly
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  have hr : |(A.ratPart s z m u h : ℝ)| = (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℝ) *
      |((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
        (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m : ℚ) : ℝ)| * hn := by
    rw [ratPart, polyPart, ← hcast]
    push_cast
    rw [abs_mul, abs_mul, Nat.abs_cast]
    ring
  rw [hr]
  have hb0 : 0 ≤ (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℝ) *
      |((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
        (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m : ℚ) : ℝ)| := by positivity
  calc (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℝ) *
        |((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
          (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m : ℚ) : ℝ)| * hn * A.P.qw u
      = ((d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℝ) *
        |((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
          (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m : ℚ) : ℝ)|) * (hn * A.P.qw u) := by ring
    _ ≤ (0.01 * exp A.P.G) * (1.6 * exp (0.4 * (A.P.e1 * A.P.G)) * exp A.P.G) :=
        mul_le_mul hB hP2 (by positivity) (by positivity)
    _ = A.cTerm := by unfold cTerm; ring


/-! ### The exponential part, place by place ((15.6)) -/

/-- The per-place bound of the exponential part:
`Σ_j R_j|ln v(α_j)| − Σ_j z v_{s,j} ln v(α_j)`, `R_j = |z|2^{−s}L/(2a_j)`. -/
noncomputable def expB (A : AuxSetup K ι) (a : ι → ℝ) (s : ℕ) (z : ℤ) (v : AbsoluteValue K ℝ) :
    ℝ :=
  ∑ j, |(z : ℝ)| * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / (2 * a j))) * |log (v (A.α j))| +
    ∑ j, (-((z : ℝ) * A.vs s j)) * log (v (A.α j))

/-- **(15.6), per place**: `ln v(ᾱ^{zλ}) ≤ expB v`. -/
theorem Hyp.log_expPart_le (hA : A.Hyp a) (s : ℕ) (z : ℤ) (u : {l // l ∈ A.L₀})
    (h : A.inLs s u) (v : AbsoluteValue K ℝ) :
    log (v (expPart A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ h z))) ≤ A.expB a s z v := by
  rw [expPart_log]
  unfold expB
  have e : ∀ j, (z • A.lam s u) j * log (v (A.α j)) =
      ((z : ℝ) * (((2 : ℝ) ^ s)⁻¹ * u.1 j)) * log (v (A.α j)) +
        (-((z : ℝ) * A.vs s j)) * log (v (A.α j)) := by
    intro j
    simp only [lam, vs, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, zsmul_eq_mul]
    ring
  simp_rw [e]
  rw [sum_add_distrib]
  refine add_le_add (sum_le_sum fun j _ ↦ ?_) le_rfl
  have h20 : 0 ≤ ((2 : ℝ) ^ s)⁻¹ := by positivity
  have hb := hA.hbox u.1 u.2 j
  calc (z : ℝ) * (((2 : ℝ) ^ s)⁻¹ * u.1 j) * log (v (A.α j))
      ≤ |(z : ℝ) * (((2 : ℝ) ^ s)⁻¹ * u.1 j) * log (v (A.α j))| := le_abs_self _
    _ = |(z : ℝ)| * (((2 : ℝ) ^ s)⁻¹ * |u.1 j|) * |log (v (A.α j))| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h20]
    _ ≤ |(z : ℝ)| * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / (2 * a j))) * |log (v (A.α j))| := by
        gcongr

lemma Hyp.finNA_expB (hA : A.Hyp a) (s : ℕ) (z : ℤ) : FinNA (A.expB a s z) := by
  unfold expB
  refine FinNA.add (FinNA.sum _ fun j _ ↦ FinNA.const_mul _ ?_)
    (FinNA.sum _ fun j _ ↦ FinNA.const_mul _ (FinNA.comp (hA.hα j) log_one))
  exact FinNA.comp (hA.hα j) (φ := fun t ↦ |log t|) (by simp)

/-- **The exponential part over all places**: `Σ_v expB v ≤ n|z|2^{−s}L`. The `v_s` part
vanishes by the product formula. -/
theorem Hyp.placeSum_expB_le (hA : A.Hyp a) (s : ℕ) (z : ℤ) :
    placeSum (A.expB a s z) ≤ A.P.n * (|(z : ℝ)| * (((2 : ℝ) ^ s)⁻¹ * A.P.L)) := by
  have hF1 : ∀ j ∈ (univ : Finset ι), FinNA fun v : AbsoluteValue K ℝ ↦
      |(z : ℝ)| * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / (2 * a j))) * |log (v (A.α j))| :=
    fun j _ ↦ FinNA.const_mul _ (FinNA.comp (hA.hα j) (φ := fun t ↦ |log t|) (by simp))
  have hF2 : ∀ j ∈ (univ : Finset ι), FinNA fun v : AbsoluteValue K ℝ ↦
      (-((z : ℝ) * A.vs s j)) * log (v (A.α j)) :=
    fun j _ ↦ FinNA.const_mul _ (FinNA.comp (hA.hα j) log_one)
  unfold expB
  rw [placeSum_add (FinNA.sum _ hF1) (FinNA.sum _ hF2), placeSum_sum _ hF1, placeSum_sum _ hF2]
  simp_rw [placeSum_const_mul, placeSum_abs_log (hA.hα _), placeSum_log (hA.hα _), mul_zero,
    sum_const_zero, add_zero]
  have hn : (A.P.n : ℝ) = ∑ _j : ι, (1 : ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one, hA.hn]
  rw [hn, sum_mul]
  refine sum_le_sum fun j _ ↦ ?_
  have ha := hA.ha j
  have hh := hA.hah j
  have h0 : 0 ≤ |(z : ℝ)| * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / (2 * a j))) := by
    have := A.hP.L_nonneg; positivity
  calc |(z : ℝ)| * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / (2 * a j))) * (2 * logHeight₁ (A.α j))
      ≤ |(z : ℝ)| * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / (2 * a j))) * (2 * a j) := by gcongr
    _ = 1 * (|(z : ℝ)| * (((2 : ℝ) ^ s)⁻¹ * A.P.L)) := by field_simp


/-! ### `Φ_s(z, m̃)` place by place ((13.3)) -/

lemma Hyp.abv_expPart_le (hA : A.Hyp a) (s : ℕ) (z : ℤ) (u : {l // l ∈ A.L₀})
    (h : A.inLs s u) (v : AbsoluteValue K ℝ) :
    v (expPart A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ h z)) ≤ exp (A.expB a s z v) := by
  have h0 : 0 < v (expPart A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ h z)) :=
    v.pos (expPart_ne_zero _)
  rw [← exp_log h0]
  exact exp_le_exp.mpr (hA.log_expPart_le s z u h v)

/-- At an archimedean place: `v(coeffS_u) q_u ≤ c e^{expB v}`. -/
lemma Hyp.coeffS_arch_le (hA : A.Hyp a) {s : ℕ} {ρ : ℝ} (hρ : A.P.PolyOK s ρ)
    (z : ℤ) (hz : |(z : ℝ)| ≤ ρ) (m : ι → ℕ) (hm : ∑ j, m j ≤ A.P.M0)
    (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) {v : AbsoluteValue K ℝ}
    (hv : v ∈ archAbsVal (K := K)) :
    v (A.coeffS s z m u) * A.P.qw u ≤ A.cTerm * exp (A.expB a s z v) := by
  have hc := A.cTerm_pos
  by_cases h : A.inLs s u.2
  · rw [A.coeffS_eq s z m u h, map_mul]
    obtain ⟨k, hk⟩ := A.ratPart_isInt s z m u h
    have hr := hA.ratPart_le hρ z hz m hm u h
    rw [hk] at hr ⊢
    have hkK : algebraMap ℚ K (k : ℚ) = (k : K) := by simp
    rw [hkK, arch_intCast hv]
    have he := hA.abv_expPart_le s z u.2 h v
    push_cast at hr
    calc |(k : ℝ)| * v (expPart A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ h z)) * A.P.qw u
        = |(k : ℝ)| * A.P.qw u * v (expPart A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ h z)) := by
          ring
      _ ≤ A.cTerm * exp (A.expB a s z v) := mul_le_mul hr he (v.nonneg _) hc.le
  · rw [A.coeffS_of_not s z m u h, map_zero, zero_mul]
    positivity

/-- At a finite place: `v(coeffS_u) ≤ e^{expB v}`. -/
lemma Hyp.coeffS_nonarch_le (hA : A.Hyp a) (s : ℕ) (z : ℤ) (m : ι → ℕ)
    (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) {v : AbsoluteValue K ℝ}
    (hv : v ∈ nonarchAbsVal (K := K)) :
    v (A.coeffS s z m u) ≤ exp (A.expB a s z v) := by
  by_cases h : A.inLs s u.2
  · rw [A.coeffS_eq s z m u h, map_mul]
    obtain ⟨k, hk⟩ := A.ratPart_isInt s z m u h
    rw [hk]
    have hkK : algebraMap ℚ K (k : ℚ) = (k : K) := by simp
    rw [hkK]
    have h1 := nonarch_intCast_le_one hv k
    have he := hA.abv_expPart_le s z u.2 h v
    calc v (k : K) * v (expPart A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ h z))
        ≤ 1 * exp (A.expB a s z v) := mul_le_mul h1 he (v.nonneg _) zero_le_one
      _ = exp (A.expB a s z v) := one_mul _
  · rw [A.coeffS_of_not s z m u h, map_zero]
    positivity

/-- **`Φ_s(z, m̃)` at an archimedean place**: `v(Φ) ≤ c e^{expB v} √J wArch(q⁻¹, v, p)`. -/
theorem Hyp.abv_phiS_arch_le (hA : A.Hyp a) {s : ℕ} {ρ : ℝ} (hρ : A.P.PolyOK s ρ)
    (z : ℤ) (hz : |(z : ℝ)| ≤ ρ) (m : ι → ℕ) (hm : ∑ j, m j ≤ A.P.M0)
    {v : AbsoluteValue K ℝ} (hv : v ∈ archAbsVal (K := K)) :
    v (A.phiS s z m) ≤ A.cTerm * exp (A.expB a s z v) *
      (√(Fintype.card (Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) : ℝ) *
        wArch (fun u ↦ (A.P.qw u)⁻¹) v A.p) := by
  unfold phiS
  refine (v.sum_le _ _).trans ?_
  have hterm : ∀ u, v (A.coeffS s z m u * A.p u) ≤
      A.cTerm * exp (A.expB a s z v) * (v (A.p u) * (A.P.qw u)⁻¹) := by
    intro u
    have hq0 : 0 < A.P.qw u := exp_pos _
    have h := hA.coeffS_arch_le hρ z hz m hm u hv
    rw [map_mul]
    calc v (A.coeffS s z m u) * v (A.p u)
        = (v (A.coeffS s z m u) * A.P.qw u) * (v (A.p u) * (A.P.qw u)⁻¹) := by
          field_simp
      _ ≤ A.cTerm * exp (A.expB a s z v) * (v (A.p u) * (A.P.qw u)⁻¹) :=
          mul_le_mul_of_nonneg_right h (by positivity)
  refine (sum_le_sum fun u _ ↦ hterm u).trans ?_
  rw [← mul_sum]
  have hc : 0 ≤ A.cTerm * exp (A.expB a s z v) := by have := A.cTerm_pos; positivity
  refine mul_le_mul_of_nonneg_left ?_ hc
  unfold wArch
  exact sum_le_sqrt_card_mul _

/-- **`Φ_s(z, m̃)` at a finite place**: `v(Φ) ≤ e^{expB v} max_u v(p_u)`. -/
theorem Hyp.abv_phiS_nonarch_le (hA : A.Hyp a) (s : ℕ) (z : ℤ) (m : ι → ℕ)
    {v : AbsoluteValue K ℝ} (hv : v ∈ nonarchAbsVal (K := K)) :
    v (A.phiS s z m) ≤ exp (A.expB a s z v) * ⨆ u, v (A.p u) := by
  unfold phiS
  refine (abv_dot_le_iSup (isNonarchimedean v hv) _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.iSup_nonneg_of_nonnegHomClass v _)
  have : Nonempty (Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) :=
    ⟨(0, ⟨A.v₀, hA.hv₀⟩)⟩
  exact ciSup_le fun u ↦ hA.coeffS_nonarch_le s z m u hv

end AuxSetup

end Matveev
