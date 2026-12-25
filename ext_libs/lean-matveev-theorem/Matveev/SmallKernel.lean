module

public import Matveev.SuccMinima
public import Matveev.Cited.Blichfeldt
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Small integer relations among vectors of a Euclidean space

Let `u_j ∈ F`, `F` Euclidean, with `‖u_j‖² ≤ b A_j²`, and let `Γ` be a group of integer relations `Σ x_j u_j = 0`,
of rank `k = n − r`. Suppose that `‖Σ x_j u_j‖ ≥ δ` for the other integer vectors. Then there are `k` independent
relations `m_i ∈ Γ` with

`(1 − bn/(12ε²)) ∏_i max_j |m_{ij}| A_j ≤ (2ε/δ)^r ∏_j A_j`   (`small_kernel`; `ε > 0` is arbitrary).

[M] Lemma 4.3 ([8], Theorem 2) is a bound of this kind, proved there from Minkowski's second theorem, the
Cauchy–Binet formula and Vaaler's theorem on sections of the cube. Here these are replaced by

* the packing form `SuccMinima.exists_minima` of Minkowski's theorem, for the part `B` of the box
  `|y_j| < 1/(2A_j)` where `‖Σ y_j u_j‖ < ε`;
* Chebyshev's inequality for the volume of `B` (`volume_box`), since `‖Σ y_j u_j‖²` has mean
  `Σ ‖u_j‖²/(12A_j²)` on the box;
* Blichfeldt's theorem, and a comparison of volumes of balls for the number of points (`card_le`).
-/

@[expose] public section

open MeasureTheory Module Set
open scoped Pointwise

namespace Matveev.SmallKernel

section Count

/-- A `δ`-separated set in a ball of radius `ρ` has at most `(1 + 2ρ/δ)^d` elements. -/
lemma card_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {δ ρ : ℝ}
    (hδ : 0 < δ) (hρ : 0 ≤ ρ) (s : Finset F) (hs : ∀ x ∈ s, ‖x‖ ≤ ρ)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ ‖x - y‖) : (s.card : ℝ) ≤ (1 + 2 * ρ / δ) ^ finrank ℝ F := by
  borelize F
  let μ : Measure F := Measure.addHaar
  have hdisj : Set.Pairwise (s : Set F) (Function.onFun Disjoint fun c ↦ Metric.ball c (δ / 2)) := by
    rintro c hc d hd hcd
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    linarith [hsep c hc d hd hcd]
  have hsub : (⋃ c ∈ s, Metric.ball (c : F) (δ / 2)) ⊆ Metric.ball 0 (ρ + δ / 2) := by
    refine iUnion₂_subset fun x hx ↦ ?_
    apply Metric.ball_subset_ball'
    rw [dist_zero_right]
    linarith [hs x hx]
  have hδ2 : 0 < δ / 2 := by linarith
  have hR : 0 < ρ + δ / 2 := by linarith
  have h1 : (s.card : ENNReal) * ENNReal.ofReal ((δ / 2) ^ finrank ℝ F) * μ (Metric.ball 0 1) ≤
      ENNReal.ofReal ((ρ + δ / 2) ^ finrank ℝ F) * μ (Metric.ball 0 1) := by
    calc (s.card : ENNReal) * ENNReal.ofReal ((δ / 2) ^ finrank ℝ F) * μ (Metric.ball 0 1)
        = μ (⋃ c ∈ s, Metric.ball (c : F) (δ / 2)) := by
          rw [measure_biUnion_finset hdisj fun c _ ↦ measurableSet_ball]
          simp only [μ.addHaar_ball_of_pos _ hδ2]
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (Metric.ball (0 : F) (ρ + δ / 2)) := measure_mono hsub
      _ = _ := μ.addHaar_ball_of_pos _ hR
  have h2 : (s.card : ENNReal) * ENNReal.ofReal ((δ / 2) ^ finrank ℝ F) ≤
      ENNReal.ofReal ((ρ + δ / 2) ^ finrank ℝ F) :=
    (ENNReal.mul_le_mul_iff_left (Metric.measure_ball_pos _ _ zero_lt_one).ne'
      measure_ball_lt_top.ne).1 h1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have e : 1 + 2 * ρ / δ = (ρ + δ / 2) / (δ / 2) := by
    field_simp
    ring
  rw [e, div_pow, le_div_iff₀ (by positivity)]
  exact h2

end Count

section Box

variable {ι : Type*} [Fintype ι]

lemma setIntegral_Ioo {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ) :
    ∫ x in Ioo (-h) h, f x = ∫ x in (-h)..h, f x := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

/-- The box `|y_j| < h_j`. -/
def box (h : ι → ℝ) : Set (ι → ℝ) := Set.univ.pi fun l ↦ Ioo (-h l) (h l)

lemma box_measurable (h : ι → ℝ) : MeasurableSet (box h) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

lemma integrableOn_box (h : ι → ℝ) {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    IntegrableOn f (box h) := by
  refine IntegrableOn.mono_set (t := Set.univ.pi fun l ↦ Icc (-h l) (h l)) ?_
    (Set.pi_mono fun l _ ↦ Ioo_subset_Icc_self)
  exact hf.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The second moments of the box. -/
lemma moment (h : ι → ℝ) (hh : ∀ l, 0 < h l) (i j : ι) [DecidableEq ι] :
    ∫ y in box h, y i * y j = if i = j then (∏ l, 2 * h l) * (h i ^ 2 / 3) else 0 := by
  have e1 : ∀ y : ι → ℝ, y i * y j =
      ∏ l, (if l = i then y l else 1) * (if l = j then y l else 1) := by
    intro y
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp
  simp only [e1]
  rw [box, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun l x ↦ (if l = i then x else 1) * (if l = j then x else 1))]
  simp only [setIntegral_Ioo (hh _)]
  split_ifs with hij
  · subst hij
    have e2 : ∀ l, (∫ x in (-h l)..(h l), (if l = i then x else 1) * (if l = i then x else 1)) =
        2 * h l * (if l = i then h i ^ 2 / 3 else 1) := by
      intro l
      split_ifs with hl
      · subst hl
        have : ∀ x : ℝ, x * x = x ^ 2 := fun x ↦ (sq x).symm
        simp only [this, integral_pow]
        push_cast
        ring
      · simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul]
        ring
    simp only [e2]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hij]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The linear map `y ↦ Σ y_j u_j`. -/
noncomputable def comb (u : ι → F) : (ι → ℝ) →ₗ[ℝ] F where
  toFun y := ∑ j, y j • u j
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

lemma comb_apply (u : ι → F) (y : ι → ℝ) : comb u y = ∑ j, y j • u j := rfl

lemma comb_continuous (u : ι → F) : Continuous (comb u) := by
  have : Continuous fun y : ι → ℝ ↦ ∑ j, y j • u j := by fun_prop
  exact this

/-- The mean of `‖Σ y_j u_j‖²` on the box. -/
lemma integral_sq (h : ι → ℝ) (hh : ∀ l, 0 < h l) (u : ι → F) :
    ∫ y in box h, ‖comb u y‖ ^ 2 = (∏ l, 2 * h l) * ∑ j, h j ^ 2 / 3 * ‖u j‖ ^ 2 := by
  classical
  have e1 : ∀ y : ι → ℝ, ‖comb u y‖ ^ 2 = ∑ i, ∑ j, y i * y j * inner ℝ (u i) (u j) := by
    intro y
    rw [← real_inner_self_eq_norm_sq, comb_apply, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  simp only [e1]
  have hint : ∀ i j, IntegrableOn (fun y : ι → ℝ ↦ y i * y j * inner ℝ (u i) (u j)) (box h) :=
    fun i j ↦ integrableOn_box h (by fun_prop)
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp only [integral_finsetSum _ fun j _ ↦ hint _ j, integral_mul_const, moment h hh, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, real_inner_self_eq_norm_sq]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

lemma volume_box_eq (h : ι → ℝ) (hh : ∀ l, 0 < h l) :
    volume (box h) = ENNReal.ofReal (∏ l, 2 * h l) := by
  rw [box, volume_pi_pi]
  simp only [Real.volume_Ioo]
  rw [ENNReal.ofReal_prod_of_nonneg fun l _ ↦ by have := hh l; positivity]
  exact Finset.prod_congr rfl fun l _ ↦ by congr 1; ring

/-- **Chebyshev** on the box: the part where `‖Σ y_j u_j‖ < ε`. -/
lemma volume_box (A : ι → ℝ) (hA : ∀ j, 0 < A j) (u : ι → F) {b ε : ℝ}
    (hu : ∀ j, ‖u j‖ ^ 2 ≤ b * A j ^ 2) (hε : 0 < ε) :
    ENNReal.ofReal ((1 - b * Fintype.card ι / (12 * ε ^ 2)) / ∏ j, A j) ≤
      volume {y : ι → ℝ | (∀ j, |y j| < 1 / (2 * A j)) ∧ ‖comb u y‖ < ε} := by
  set h : ι → ℝ := fun j ↦ 1 / (2 * A j) with hh
  have hh0 : ∀ j, 0 < h j := fun j ↦ by have := hA j; simp only [hh]; positivity
  have hprod : ∏ l, 2 * h l = (∏ j, A j)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have := (hA j).ne'
    simp only [hh]
    field_simp
  have hΩ : 0 < ∏ j, A j := Finset.prod_pos fun j _ ↦ hA j
  set G : Set (ι → ℝ) := {y | (∀ j, |y j| < h j) ∧ ‖comb u y‖ < ε} with hG
  set Bd : Set (ι → ℝ) := {y | ε ^ 2 ≤ ‖comb u y‖ ^ 2} with hBd
  have hBdm : MeasurableSet Bd :=
    measurableSet_le measurable_const ((comb_continuous u).norm.pow 2).measurable
  have hcover : box h ⊆ G ∪ (box h ∩ Bd) := by
    intro y hy
    rcases lt_or_ge ‖comb u y‖ ε with hlt | hge
    · exact Or.inl ⟨fun j ↦ abs_lt.mpr (hy j (Set.mem_univ j)), hlt⟩
    · exact Or.inr ⟨hy, pow_le_pow_left₀ hε.le hge 2⟩
  have hcheb : volume (box h ∩ Bd) ≤
      ENNReal.ofReal (b * Fintype.card ι / (12 * ε ^ 2) / ∏ j, A j) := by
    have hfin : volume (box h ∩ Bd) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_left)
      rw [volume_box_eq h hh0]
      exact ENNReal.ofReal_ne_top
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (box h))
      (f := fun y ↦ ‖comb u y‖ ^ 2) (Filter.Eventually.of_forall fun y ↦ by positivity)
      (integrableOn_box h ((comb_continuous u).norm.pow 2)) (ε ^ 2)
    rw [integral_sq h hh0 u, hprod] at h1
    have h2 : (volume.restrict (box h)).real Bd = (volume (box h ∩ Bd)).toReal := by
      rw [Measure.real, Measure.restrict_apply hBdm, inter_comm]
    change ε ^ 2 * (volume.restrict (box h)).real Bd ≤ _ at h1
    rw [h2] at h1
    have h3 : ∑ j, h j ^ 2 / 3 * ‖u j‖ ^ 2 ≤ b * Fintype.card ι / 12 := by
      calc ∑ j, h j ^ 2 / 3 * ‖u j‖ ^ 2 ≤ ∑ _j : ι, b / 12 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hj := hA j
            calc h j ^ 2 / 3 * ‖u j‖ ^ 2 ≤ h j ^ 2 / 3 * (b * A j ^ 2) :=
                  mul_le_mul_of_nonneg_left (hu j) (by positivity)
              _ = b / 12 := by
                  simp only [hh]
                  field_simp
                  ring
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : ε ^ 2 * (volume (box h ∩ Bd)).toReal ≤
        (∏ j, A j)⁻¹ * (b * Fintype.card ι / 12) :=
      h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    have e : b * Fintype.card ι / (12 * ε ^ 2) / ∏ j, A j =
        (∏ j, A j)⁻¹ * (b * Fintype.card ι / 12) / ε ^ 2 := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have h5 : volume (box h) ≤ volume G +
      ENNReal.ofReal (b * Fintype.card ι / (12 * ε ^ 2) / ∏ j, A j) :=
    (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add_right hcheb _))
  rw [volume_box_eq h hh0, hprod] at h5
  have hb : 0 ≤ b * Fintype.card ι / (12 * ε ^ 2) / ∏ j, A j := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
    · simp
    · have : 0 ≤ b := by
        have h1 := (sq_nonneg _).trans (hu j)
        have h2 : 0 < A j ^ 2 := pow_pos (hA j) 2
        exact nonneg_of_mul_nonneg_left h1 h2
      positivity
  have e2 : (1 - b * Fintype.card ι / (12 * ε ^ 2)) / ∏ j, A j =
      (∏ j, A j)⁻¹ - b * Fintype.card ι / (12 * ε ^ 2) / ∏ j, A j := by
    rw [sub_div, one_div]
  rw [e2, ENNReal.ofReal_sub _ hb]
  exact tsub_le_iff_right.mpr h5

end Box

/-- **Small relations**, see the module docstring. -/
theorem small_kernel {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : ι → ℝ) (hA : ∀ j, 0 < A j) (u : ι → F) {b δ : ℝ}
    (hu : ∀ j, ‖u j‖ ^ 2 ≤ b * A j ^ 2) (hδ : 0 < δ) (Γ : AddSubgroup (ι → ℝ))
    (hΓ : Γ ≤ intLattice ι) (hΓ0 : ∀ γ ∈ Γ, comb u γ = 0)
    (hsep : ∀ x ∈ intLattice ι, x ∉ Γ → δ ≤ ‖comb u x‖) {k : ℕ}
    (hk : finrank ℝ (Submodule.span ℝ (Γ : Set (ι → ℝ))) = k) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : Fin k → ι → ℝ, LinearIndependent ℝ m ∧ (∀ i, m i ∈ Γ) ∧
      (1 - b * Fintype.card ι / (12 * ε ^ 2)) * ∏ i, ‖fun j ↦ m i j * A j‖ ≤
        (2 * ε / δ) ^ (Fintype.card ι - k) * ∏ j, A j := by
  classical
  set B : Set (ι → ℝ) := {y | (∀ j, |y j| < 1 / (2 * A j)) ∧ ‖comb u y‖ < ε} with hB
  have hBo : IsOpen B := by
    have h1 : IsOpen {y : ι → ℝ | ∀ j, |y j| < 1 / (2 * A j)} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_lt (by fun_prop) continuous_const
    exact h1.inter (isOpen_lt (comb_continuous u).norm continuous_const)
  have hBc : Convex ℝ B := by
    intro x hx y hy a c ha hc hac
    have hlt : ∀ p q r : ℝ, p < r → q < r → a * p + c * q < r := by
      intro p q r hp hq
      rcases ha.eq_or_lt with h0 | h0
      · have : c = 1 := by linarith
        rw [← h0, this]; linarith
      · have h1 : a * p < a * r := mul_lt_mul_of_pos_left hp h0
        have h2 : c * q ≤ c * r := mul_le_mul_of_nonneg_left hq.le hc
        have h3 : a * r + c * r = r := by rw [← add_mul, hac, one_mul]
        linarith
    refine ⟨fun j ↦ ?_, ?_⟩
    · refine lt_of_le_of_lt ?_ (hlt _ _ _ (hx.1 j) (hy.1 j))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc]
    · refine lt_of_le_of_lt ?_ (hlt _ _ _ hx.2 hy.2)
      rw [map_add, map_smul, map_smul]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]
  set g : (ι → ℝ) → ℝ := fun y ↦ ‖fun j ↦ y j * A j‖ with hg
  have hgB : ∀ t : ℝ, 0 < t → ∀ x ∈ t • B, ∀ y ∈ t • B, x - y ∈ Γ → g (x - y) < t := by
    rintro t ht _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ -
    rw [hg]
    refine (pi_norm_lt_iff ht).mpr fun j ↦ ?_
    have h1 := hx.1 j
    have h2 := hy.1 j
    have hj := hA j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    have e : (t * x j - t * y j) * A j = t * ((x j - y j) * A j) := by ring
    rw [e, abs_mul, abs_of_pos ht, abs_mul, abs_of_pos hj]
    have h3 : |x j - y j| * A j < 1 := by
      have h4 : |x j - y j| ≤ |x j| + |y j| := abs_sub _ _
      have h5 : |x j - y j| < 1 / A j := by
        have e2 : 1 / A j = 1 / (2 * A j) + 1 / (2 * A j) := by field_simp; norm_num
        rw [e2]
        linarith
      rwa [lt_div_iff₀ hj] at h5
    calc t * (|x j - y j| * A j) < t * 1 := mul_lt_mul_of_pos_left h3 ht
      _ = t := mul_one t
  have hgpos : ∀ γ ∈ Γ, γ ≠ 0 → 0 < g γ := by
    intro γ _ hne
    rw [hg]
    refine norm_pos_iff.mpr fun h0 ↦ hne (funext fun j ↦ ?_)
    have := congrFun h0 j
    exact (mul_eq_zero.mp this).resolve_right (hA j).ne'
  have hgfin : ∀ R : ℝ, {γ | γ ∈ Γ ∧ g γ ≤ R}.Finite := by
    intro R
    have hf : (Set.univ.pi fun j : ι ↦
        ((fun z : ℤ ↦ (z : ℝ)) '' Icc (-⌈R / A j⌉) ⌈R / A j⌉)).Finite :=
      Set.Finite.pi fun j ↦ (Set.finite_Icc _ _).image _
    refine hf.subset ?_
    rintro γ ⟨hγ, hR⟩ j -
    obtain ⟨z, hz⟩ := hΓ hγ j
    refine ⟨z, ?_, hz.symm⟩
    have h1 : |γ j * A j| ≤ R := (norm_le_pi_norm (fun j ↦ γ j * A j) j).trans hR
    rw [abs_mul, abs_of_pos (hA j), hz, ← le_div_iff₀ (hA j)] at h1
    obtain ⟨h2, h3⟩ := abs_le.mp (h1.trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩
  obtain ⟨m, hm, hmΓ, t₀, ht₀⟩ := SuccMinima.exists_minima volume hBo hBc Γ g hgB hgpos hgfin hk
  refine ⟨m, hm, hmΓ, ?_⟩
  have hfr : finrank ℝ (ι → ℝ) = Fintype.card ι := Module.finrank_fintype_fun_eq_card ℝ
  rw [hfr] at ht₀
  set n := Fintype.card ι with hn
  set Ω := ∏ j, A j with hΩdef
  have hΩ : 0 < Ω := Finset.prod_pos fun j _ ↦ hA j
  set p := 1 - b * n / (12 * ε ^ 2) with hp
  set G := ∏ i, g (m i) with hG
  have hG0 : 0 ≤ G := Finset.prod_nonneg fun i _ ↦ norm_nonneg _
  -- the rank of the map
  have hrank : finrank ℝ (LinearMap.range (comb u)) ≤ n - k := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (comb u)
    rw [hfr] at h1
    have h2 : Submodule.span ℝ (Γ : Set (ι → ℝ)) ≤ LinearMap.ker (comb u) :=
      Submodule.span_le.mpr fun γ hγ ↦ LinearMap.mem_ker.mpr (hΓ0 γ hγ)
    have h3 := Submodule.finrank_mono h2
    omega
  have key : ∀ t ≥ max t₀ 1, G * p / Ω ≤ (1 / t + 2 * ε / δ) ^ (n - k) := by
    intro t ht
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
    have htp : 0 < t := by linarith
    obtain ⟨S, hSm, hSB, hSp, hSv⟩ := ht₀ t ((le_max_left _ _).trans ht)
    have hSb : Bornology.IsBounded S := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨∑ j, t * (1 / (2 * A j)), fun x hx ↦ ?_⟩
      obtain ⟨y, hy, rfl⟩ := hSB hx
      have hnn : ∀ j, 0 ≤ t * (1 / (2 * A j)) := fun j ↦ by have := hA j; positivity
      rw [Metric.mem_closedBall, dist_zero_right,
        pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ ↦ hnn j)]
      intro j
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos htp]
      exact (mul_le_mul_of_nonneg_left (hy.1 j).le htp.le).trans
        (Finset.single_le_sum (f := fun j ↦ t * (1 / (2 * A j))) (fun i _ ↦ hnn i)
          (Finset.mem_univ j))
    obtain ⟨v₀, Q, hQS, hQΛ, hQ⟩ := blichfeldt_count (intLattice ι) le_rfl
      (by rw [AddSubgroup.relIndex_self]; exact one_ne_zero) S hSm hSb
    rw [AddSubgroup.relIndex_self, Nat.cast_one, one_mul] at hQ
    -- the points are separated
    have hsepQ : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ ‖comb u x - comb u y‖ := by
      intro x hx y hy hne
      have h1 : x - y ∈ intLattice ι := by
        have := (intLattice ι).sub_mem (hQΛ x hx) (hQΛ y hy)
        simpa using this
      rw [← map_sub]
      exact hsep _ h1 fun h2 ↦ hne (hSp x (hQS hx) y (hQS hy) h2)
    set f : (ι → ℝ) → LinearMap.range (comb u) := fun y ↦ (comb u).rangeRestrict y with hf
    have hnorm : ∀ x y, ‖f x - f y‖ = ‖comb u x - comb u y‖ := fun x y ↦ rfl
    have hinj : Set.InjOn f Q := by
      intro x hx y hy hxy
      by_contra hne
      have h1 := hsepQ x hx y hy hne
      rw [← hnorm, hxy, sub_self, norm_zero] at h1
      linarith
    have hcount : (Q.card : ℝ) ≤ (1 + 2 * (t * ε) / δ) ^ (n - k) := by
      have h1 := card_le hδ (by positivity : 0 ≤ t * ε) (Q.image f) (fun x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨z, hz, rfl⟩ := hSB (hQS hy)
          change ‖comb u (t • z)‖ ≤ t * ε
          rw [map_smul, norm_smul, Real.norm_of_nonneg htp.le]
          exact mul_le_mul_of_nonneg_left hz.2.le htp.le) (fun x hx y hy hxy ↦ by
          obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hy
          rw [hnorm]
          exact hsepQ x hx' y hy' fun h ↦ hxy (by rw [h]))
      rw [Finset.card_image_of_injOn hinj] at h1
      refine h1.trans (pow_le_pow_right₀ ?_ hrank)
      have : 0 ≤ 2 * (t * ε) / δ := by positivity
      linarith
    have hvol : ENNReal.ofReal (G * t ^ (n - k)) * ENNReal.ofReal (p / Ω) ≤
        ENNReal.ofReal ((1 + 2 * (t * ε) / δ) ^ (n - k)) := by
      calc ENNReal.ofReal (G * t ^ (n - k)) * ENNReal.ofReal (p / Ω)
          ≤ ENNReal.ofReal (G * t ^ (n - k)) * volume B := by
            gcongr
            exact volume_box A hA u hu hε
        _ ≤ volume S := hSv
        _ ≤ Q.card := hQ
        _ = ENNReal.ofReal Q.card := (ENNReal.ofReal_natCast _).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal hcount
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol
    have e1 : (1 + 2 * (t * ε) / δ) ^ (n - k) = t ^ (n - k) * (1 / t + 2 * ε / δ) ^ (n - k) := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [e1] at hvol
    have e2 : G * t ^ (n - k) * (p / Ω) = t ^ (n - k) * (G * p / Ω) := by ring
    rw [e2] at hvol
    exact le_of_mul_le_mul_left hvol (pow_pos htp _)
  have hlim : Filter.Tendsto (fun t : ℝ ↦ (1 / t + 2 * ε / δ) ^ (n - k)) Filter.atTop
      (nhds ((0 + 2 * ε / δ) ^ (n - k))) := by
    refine Filter.Tendsto.pow (Filter.Tendsto.add ?_ tendsto_const_nhds) _
    exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).congr fun t ↦ (one_div t).symm
  have hfin := ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨_, key⟩)
  rw [zero_add, div_le_iff₀ hΩ] at hfin
  linarith

end Matveev.SmallKernel
