module

public import Matveev.Half18
public import Matveev.Cited.HeightBaseChange
public import Matveev.SigmaPlace

/-!
# Bounds for `Φ'_s(x/2, m̃)` in `K_n` ([M] §18)

Blueprint M6c5d4b. For `x = 2y + 1`, `s < S`, `|x/2| ≤ ρ` with `PolyOK s ρ`:
* `|k_u|q_u ≤ c` (`Hyp.kHalf_le`), the integer-point bound of `ratPart_le` at `x/2`;
* at every absolute value `w` of `K_n`: `w(δ_u) ≤ e^{expBH w}`, with the bound
  `expBH w = Σ_j |x/2|2^{−s}L/(2a_j)|ln w(α_j)| − Σ_j (x/2)v_{s,j} ln w(α_j)` (`Hyp.abv_deltaH_le`),
  from `ln w(δ_u) = Σ_j (x/2)λ_{u,j} ln w(α_j)`;
* over all places of `K_n`: `Σ_w expBH ≤ ([K_n:ℚ]/D)·n|x/2|2^{−s}L` (`Hyp.placeSum_expBH_le`),
  by the product formula in `K_n` and base change of heights.
-/

@[expose] public section

open Real Finset Height AdmissibleAbsValues

namespace Matveev

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ} (B : HalfData A.σ A.α A.ℓ)

/-- **The coefficients at `x/2`**: `|k_u|q_u ≤ c`. -/
theorem Hyp.kHalf_le (hA : A.Hyp a) {s : ℕ} (hs : s < A.P.S) {ρ : ℝ} (hρ : A.P.PolyOK s ρ)
    (y : ℤ) (hz : |((2 * y + 1 : ℤ) : ℝ) / 2| ≤ ρ) (m : ι → ℕ) (hm : ∑ j, m j ≤ A.P.M0)
    (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) :
    |(A.kHalf s (2 * y + 1) m u : ℝ)| * A.P.qw u ≤ A.cTerm := by
  classical
  have hq0 : 0 < A.P.qw u := exp_pos _
  by_cases h : A.inLs s u.2
  swap
  · have : A.kHalf s (2 * y + 1) m u = 0 := by unfold kHalf; simp [h]
    rw [this]; simp; exact A.cTerm_pos.le
  have hk := A.kHalf_eq s (2 * y + 1) m u h
  have hkr : (A.kHalf s (2 * y + 1) m u : ℝ) = (A.ratHalf s (2 * y + 1) m u h : ℝ) := by
    rw [← hk]; push_cast; rfl
  rw [hkr]
  -- the binomial part
  have hB := hA.binom_jet s m 0 (by simpa using hm) u.2 h le_rfl
    (by have := A.hP.n_ge; have := A.hP.L_nonneg; have := A.hP.hB
        exact mul_nonneg (by linarith) (by positivity))
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at hB
  -- the polynomial part, through `ℂ` at `z = x/2`
  set z : ℂ := ((((2 * y + 1 : ℤ) : ℝ) / 2 : ℝ) : ℂ) with hzdef
  have hzc : ‖z‖ ≤ ρ := by rw [hzdef, Complex.norm_real, Real.norm_eq_abs]; exact hz
  have hpoly := A.hP.poly_bound_rho A.hP.one_le_H hρ z hzc (m A.j₀) u.1
    (Nat.lt_succ_iff.mp u.1.2)
  have h1 : 1 ≤ (1 + (2 : ℝ) ^ (A.P.S - s)) ^ m A.j₀ := one_le_pow₀ (by
    have : (0 : ℝ) ≤ 2 ^ (A.P.S - s) := by positivity
    linarith)
  have hcast : |(((Polynomial.hasseDeriv (m A.j₀) (genBinom ℚ A.P.H u.1)).eval
      ((2 ^ (A.P.S - s - 1) * (2 * y + 1) : ℤ) : ℚ) : ℚ) : ℝ)| =
      ‖(Polynomial.hasseDeriv (m A.j₀) (genBinom ℂ A.P.H u.1)).eval ((2 : ℂ) ^ (A.P.S - s) * z)‖ := by
    have key : (Polynomial.hasseDeriv (m A.j₀) (genBinom ℂ A.P.H u.1)).eval
        ((2 : ℂ) ^ (A.P.S - s) * z) =
        ((((Polynomial.hasseDeriv (m A.j₀) (genBinom ℚ A.P.H u.1)).eval
          ((2 ^ (A.P.S - s - 1) * (2 * y + 1) : ℤ) : ℚ) : ℚ)) : ℂ) := by
      rw [hasse_genBinom_cast]; congr 1
      have : A.P.S - s = (A.P.S - s - 1) + 1 := by omega
      rw [hzdef, this, pow_succ]; push_cast; ring
    rw [key, Complex.norm_ratCast]
  set hn := ‖(Polynomial.hasseDeriv (m A.j₀) (genBinom ℂ A.P.H u.1)).eval
    ((2 : ℂ) ^ (A.P.S - s) * z)‖ with hhn
  have hqe : A.P.qw u = exp (A.P.C0N * ((A.P.L0 : ℝ) - (u.1 : ℕ))) := rfl
  have hP2 : hn * A.P.qw u ≤ 1.6 * exp (0.4 * (A.P.e1 * A.P.G)) * exp A.P.G := by
    rw [hqe]
    refine le_trans ?_ hpoly
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  have hr : |(A.ratHalf s (2 * y + 1) m u h : ℝ)| = (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℝ) *
      |((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
        (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m : ℚ) : ℝ)| * hn := by
    rw [ratHalf, polyPart, ← hcast]
    push_cast
    rw [abs_mul, abs_mul, Nat.abs_cast]
    ring
  rw [hr]
  calc (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℝ) *
        |((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
          (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m : ℚ) : ℝ)| * hn * A.P.qw u
      = ((d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℝ) *
        |((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
          (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m : ℚ) : ℝ)|) * (hn * A.P.qw u) := by ring
    _ ≤ (0.01 * exp A.P.G) * (1.6 * exp (0.4 * (A.P.e1 * A.P.G)) * exp A.P.G) :=
        mul_le_mul hB hP2 (by positivity) (by positivity)
    _ = A.cTerm := by unfold cTerm; ring

/-- The per-place bound of the exponential part at `x/2` (over `K_n`). -/
noncomputable def expBH (a : ι → ℝ) (s : ℕ) (y : ℤ) (w : AbsoluteValue B.halfField ℝ) : ℝ :=
  ∑ j, |((2 * y + 1 : ℤ) : ℝ) / 2| * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / (2 * a j))) *
      |log (w (A.ιL B (A.α j)))| +
    ∑ j, (-((((2 * y + 1 : ℤ) : ℝ) / 2) * A.vs s j)) * log (w (A.ιL B (A.α j)))

/-- **The exponential part at `x/2`, per place of `K_n`**: `w(δ_u) ≤ e^{expBH w}`. -/
theorem Hyp.abv_deltaH_le (hA : A.Hyp a) (s : ℕ) (y : ℤ)
    (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) (w : AbsoluteValue B.halfField ℝ) :
    w (A.deltaH B s y u) ≤ exp (expBH B a s y w) := by
  classical
  by_cases h : A.inLs s u.2
  swap
  · have : A.deltaH B s y u = 0 := by unfold deltaH; simp [h]
    rw [this, map_zero]; exact (exp_pos _).le
  obtain ⟨hcoe, hsq⟩ := (B.exists_half h).choose_spec
  set hh := (B.exists_half h).choose with hhdef
  have hd : A.deltaH B s y u =
      A.ιL B (expPart A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ h y)) * hh := by
    unfold deltaH; simp only [h, ↓reduceDIte]; rfl
  have hh0 : hh ≠ 0 := by
    intro h0; rw [h0] at hcoe; exact halfRoot_ne_zero A.ℓ _ (by rw [← hcoe]; rfl)
  have he0 : A.ιL B (expPart A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ h y)) ≠ 0 :=
    (map_ne_zero _).mpr (expPart_ne_zero _)
  -- `ln w(δ_u) = Σ_j (x/2)λ_j ln w(α_j)`
  set v : AbsoluteValue K ℝ := w.comp (A.ιL B).injective
  have hv : ∀ x : K, v x = w (A.ιL B x) := fun x ↦ rfl
  have hlog1 := expPart_log (AddSubgroup.zsmul_mem _ h y) v
  simp only [hv] at hlog1
  have hlog2 := B.log_half h hsq w
  have hlog : log (w (A.deltaH B s y u)) =
      ∑ j, ((((2 * y + 1 : ℤ) : ℝ) / 2) * A.lam s u.2 j) * log (w (A.ιL B (A.α j))) := by
    rw [hd, map_mul, log_mul (w.pos he0).ne' (w.pos hh0).ne', hlog1, hlog2, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, zsmul_eq_mul]
    push_cast; ring
  have hpos : 0 < w (A.deltaH B s y u) := by
    rw [hd, map_mul]; exact mul_pos (w.pos he0) (w.pos hh0)
  rw [← exp_log hpos, hlog]
  refine exp_le_exp.mpr ?_
  unfold expBH
  have e : ∀ j, ((((2 * y + 1 : ℤ) : ℝ) / 2) * A.lam s u.2 j) * log (w (A.ιL B (A.α j))) =
      ((((2 * y + 1 : ℤ) : ℝ) / 2) * (((2 : ℝ) ^ s)⁻¹ * u.2.1 j)) * log (w (A.ιL B (A.α j))) +
        (-((((2 * y + 1 : ℤ) : ℝ) / 2) * A.vs s j)) * log (w (A.ιL B (A.α j))) := by
    intro j
    simp only [lam, vs, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  simp_rw [e]
  rw [sum_add_distrib]
  refine add_le_add (sum_le_sum fun j _ ↦ ?_) le_rfl
  have h20 : 0 ≤ ((2 : ℝ) ^ s)⁻¹ := by positivity
  have hb := hA.hbox u.2.1 u.2.2 j
  calc ((((2 * y + 1 : ℤ) : ℝ) / 2) * (((2 : ℝ) ^ s)⁻¹ * u.2.1 j)) * log (w (A.ιL B (A.α j)))
      ≤ |((((2 * y + 1 : ℤ) : ℝ) / 2) * (((2 : ℝ) ^ s)⁻¹ * u.2.1 j)) *
          log (w (A.ιL B (A.α j)))| := le_abs_self _
    _ = |((2 * y + 1 : ℤ) : ℝ) / 2| * (((2 : ℝ) ^ s)⁻¹ * |u.2.1 j|) *
          |log (w (A.ιL B (A.α j)))| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h20]
    _ ≤ |((2 * y + 1 : ℤ) : ℝ) / 2| * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / (2 * a j))) *
          |log (w (A.ιL B (A.α j)))| := by gcongr

lemma Hyp.finNA_expBH (hA : A.Hyp a) (s : ℕ) (y : ℤ) : FinNA (expBH B a s y) := by
  unfold expBH
  have hα : ∀ j, A.ιL B (A.α j) ≠ 0 := fun j ↦ (map_ne_zero _).mpr (hA.hα j)
  refine FinNA.add (FinNA.sum _ fun j _ ↦ FinNA.const_mul _ ?_)
    (FinNA.sum _ fun j _ ↦ FinNA.const_mul _ (FinNA.comp (hα j) log_one))
  exact FinNA.comp (hα j) (φ := fun t ↦ |log t|) (by simp)

/-- **The exponential part over all places of `K_n`**:
`Σ_w expBH ≤ ([K_n:ℚ]/D)·n|x/2|2^{−s}L`. -/
theorem Hyp.placeSum_expBH_le (hA : A.Hyp a) (s : ℕ) (y : ℤ) :
    placeSum (expBH B a s y) ≤ (Module.finrank ℚ B.halfField : ℝ) / A.P.D *
      (A.P.n * (|((2 * y + 1 : ℤ) : ℝ) / 2| * (((2 : ℝ) ^ s)⁻¹ * A.P.L))) := by
  have hα : ∀ j, A.ιL B (A.α j) ≠ 0 := fun j ↦ (map_ne_zero _).mpr (hA.hα j)
  have hF1 : ∀ j ∈ (univ : Finset ι), FinNA fun w : AbsoluteValue B.halfField ℝ ↦
      |((2 * y + 1 : ℤ) : ℝ) / 2| * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / (2 * a j))) *
        |log (w (A.ιL B (A.α j)))| :=
    fun j _ ↦ FinNA.const_mul _ (FinNA.comp (hα j) (φ := fun t ↦ |log t|) (by simp))
  have hF2 : ∀ j ∈ (univ : Finset ι), FinNA fun w : AbsoluteValue B.halfField ℝ ↦
      (-((((2 * y + 1 : ℤ) : ℝ) / 2) * A.vs s j)) * log (w (A.ιL B (A.α j))) :=
    fun j _ ↦ FinNA.const_mul _ (FinNA.comp (hα j) log_one)
  unfold expBH
  rw [placeSum_add (FinNA.sum _ hF1) (FinNA.sum _ hF2), placeSum_sum _ hF1, placeSum_sum _ hF2]
  simp_rw [placeSum_const_mul, placeSum_abs_log (hα _), placeSum_log (hα _), mul_zero,
    sum_const_zero, add_zero]
  have hD0 : (0 : ℝ) < A.P.D := by linarith [A.hP.hD]
  have hn : (A.P.n : ℝ) = ∑ _j : ι, (1 : ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one, hA.hn]
  rw [hn, sum_mul, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have ha := hA.ha j
  have hh := hA.hah j
  -- the base change of the height
  have hbc := logHeight₁_ringHom (A.ιL B) (A.α j)
  rw [← hA.hD] at hbc
  have hLh : logHeight₁ (A.ιL B (A.α j)) =
      (Module.finrank ℚ B.halfField : ℝ) / A.P.D * logHeight₁ (A.α j) := by
    field_simp; linarith
  rw [hLh]
  have h0 : 0 ≤ |((2 * y + 1 : ℤ) : ℝ) / 2| * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / (2 * a j))) := by
    have := A.hP.L_nonneg; positivity
  have hq : 0 ≤ (Module.finrank ℚ B.halfField : ℝ) / A.P.D := by positivity
  calc |((2 * y + 1 : ℤ) : ℝ) / 2| * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / (2 * a j))) *
        (2 * ((Module.finrank ℚ B.halfField : ℝ) / A.P.D * logHeight₁ (A.α j)))
      ≤ |((2 * y + 1 : ℤ) : ℝ) / 2| * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / (2 * a j))) *
        (2 * ((Module.finrank ℚ B.halfField : ℝ) / A.P.D * a j)) := by gcongr
    _ = (Module.finrank ℚ B.halfField : ℝ) / A.P.D *
        (1 * (|((2 * y + 1 : ℤ) : ℝ) / 2| * (((2 : ℝ) ^ s)⁻¹ * A.P.L))) := by
        field_simp


/-- The embedding `σ' : K_n → ℂ` (the inclusion). -/
noncomputable abbrev σL : B.halfField →+* ℂ := (B.halfField).val.toRingHom

/-- `|e^{−(x/2)v_s·ℓ}| ≤ e^{expBH(v_{σ'})}`. -/
lemma Hyp.norm_exp_neg_half_le (hA : A.Hyp a) (s : ℕ) (y : ℤ) :
    ‖Complex.exp (-(A.dot (A.vs s) * ((((2 * y + 1 : ℤ) : ℝ) / 2 : ℝ) : ℂ)))‖ ≤
      exp (expBH B a s y (NumberField.place (σL B))) := by
  rw [Complex.norm_exp]
  refine exp_le_exp.mpr ?_
  set c : ℝ := ((2 * y + 1 : ℤ) : ℝ) / 2 with hc
  have hre : (-(A.dot (A.vs s) * (c : ℂ))).re =
      ∑ j, (-(c * A.vs s j)) * log ‖A.σ (A.α j)‖ := by
    unfold dot
    rw [Complex.neg_re, sum_mul, Complex.re_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    have : ((A.vs s j : ℂ) * A.ℓ j * (c : ℂ)).re = A.vs s j * c * (A.ℓ j).re := by
      simp [Complex.mul_re]; ring
    rw [this, re_ℓ]; ring
  rw [hre]
  unfold expBH
  simp only [NumberField.place_apply]
  have hσ : ∀ j, ‖(σL B) (A.ιL B (A.α j))‖ = ‖A.σ (A.α j)‖ := fun j ↦ rfl
  simp only [hσ]
  rw [← hc]
  have h0 : 0 ≤ ∑ j, |c| * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / (2 * a j))) * |log ‖A.σ (A.α j)‖| := by
    refine sum_nonneg fun j _ ↦ ?_
    have := A.hP.L_nonneg; have := hA.ha j; positivity
  linarith

/-- **The place of `σ'`**: `|σ'Φ'_s(x/2, m̃)| ≤ e^{expBH(v_{σ'})}(|f_s(x/2)| + |Δ₀(x/2)|)`. -/
theorem Hyp.norm_phiHalf_le (hA : A.Hyp a) {s : ℕ} (hs : s < A.P.S) (y : ℤ) (m : ι → ℕ) :
    ‖(σL B) (A.phiHalf B s y m)‖ ≤ exp (expBH B a s y (NumberField.place (σL B))) *
      (‖A.fS s m ((((2 * y + 1 : ℤ) : ℝ) / 2 : ℝ) : ℂ)‖ +
        ‖A.delta0 s m ((((2 * y + 1 : ℤ) : ℝ) / 2 : ℝ) : ℂ)‖) := by
  set z : ℂ := ((((2 * y + 1 : ℤ) : ℝ) / 2 : ℝ) : ℂ) with hz
  have hval : (σL B) (A.phiHalf B s y m) = A.strue s m z := by
    have := A.coe_phiHalf B hs y m
    rw [show (σL B) (A.phiHalf B s y m) = ((A.phiHalf B s y m : B.halfField) : ℂ) from rfl, this,
      hz]
    push_cast; rfl
  rw [hval]
  have e : A.strue s m z = Complex.exp (-(A.dot (A.vs s) * z)) * (A.fS s m z + A.delta0 s m z) := by
    rw [← exp_strue_eq, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      one_mul]
  rw [e, norm_mul]
  exact mul_le_mul (hA.norm_exp_neg_half_le B s y) (norm_add_le _ _) (norm_nonneg _)
    (exp_pos _).le


/-- The multiplicity of the place of `σ'` is at least that of `σ`: if `σ'` is real, so is
`σ = σ' ∘ ι_L`. -/
lemma kapSigma_le (B : HalfData A.σ A.α A.ℓ) :
    A.kapSigma ≤ (by classical exact
      ((archAbsVal (K := B.halfField)).count (NumberField.place (σL B)) : ℝ)) := by
  classical
  unfold kapSigma
  have h1 := NumberField.count_multisetInfinitePlace_eq_mult (NumberField.InfinitePlace.mk A.σ)
  have h2 := NumberField.count_multisetInfinitePlace_eq_mult
    (NumberField.InfinitePlace.mk (σL B))
  change (((NumberField.multisetInfinitePlace K).count (NumberField.InfinitePlace.mk A.σ).val :
      ℕ) : ℝ) ≤ (((NumberField.multisetInfinitePlace B.halfField).count
        (NumberField.InfinitePlace.mk (σL B)).val : ℕ) : ℝ)
  rw [h1, h2]
  unfold NumberField.InfinitePlace.mult
  have hcomp : (σL B).comp (A.ιL B) = A.σ := by ext x; rfl
  by_cases hr : NumberField.InfinitePlace.IsReal (NumberField.InfinitePlace.mk (σL B))
  · have hr' : NumberField.InfinitePlace.IsReal (NumberField.InfinitePlace.mk A.σ) := by
      rw [NumberField.InfinitePlace.isReal_mk_iff] at hr ⊢
      rw [← hcomp]; exact NumberField.ComplexEmbedding.IsReal.comp _ hr
    simp only [hr', ↓reduceIte]
    split_ifs <;> norm_num
  · simp only [hr, ↓reduceIte]
    split_ifs <;> norm_num

end AuxSetup

end Matveev
