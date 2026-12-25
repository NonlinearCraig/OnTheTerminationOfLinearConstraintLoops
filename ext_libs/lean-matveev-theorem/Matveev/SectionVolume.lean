module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The part of a box where a linear map is small

Let `T(w) = Σ w_j ℓ_j` be a linear map from a box to a real normed space `E` of dimension `m`,
with `‖T‖ ≤ R` on the box. Then the part of the box where `‖T‖ ≤ r` has at least `(r/R)^m` of the
volume of the box (`volume_small_ge`). [M] §10 gets this from the Brunn–Minkowski theorem ([1]
Lemma 5.1). For a box there is a more elementary argument, used here.

`volume_mono_ray` is a case of Anderson's inequality (T. W. Anderson, Proc. Amer. Math. Soc. **6**
(1955), 170–176), which holds for any symmetric convex body in place of the box. Its usual proof
uses Brunn–Minkowski; a box only needs the one-dimensional case, one coordinate at a time.

* `volume_mono_ray`: if `S ⊆ E` is closed, convex and symmetric, then
  `G_S(x) = vol{w ∈ box : x − T w ∈ S}` satisfies `G_S(x) ≤ G_S(t x)` for `0 ≤ t ≤ 1`.
  Induction on the number of coordinates. Integrating out one coordinate gives the length of an
  interval, and the length of a compact interval `I` is the measure of `{s ≥ 0 : I ∩ (I − s) ≠ ∅}`.
  So `G_S(x) = ∫_{s ≥ 0} G_{S'_s}(x) ds`, where each `S'_s` is again closed, convex and symmetric.
* Take `S` to be the ball of radius `δ`, integrate `G_S` over the balls of radii `r − δ` and
  `R + δ`, and compare the two integrals by scaling. Then let `δ → 0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace Matveev.SectionVolume

/-- A compact interval `I` has the same length as `{s ≥ 0 : ∃ u, u ∈ I ∧ u + s ∈ I}`. -/
lemma volume_interval {I : Set ℝ} (hI : IsCompact I) (hc : Convex ℝ I) :
    volume I = volume {s : ℝ | 0 ≤ s ∧ ∃ u, u ∈ I ∧ u + s ∈ I} := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨p, q, hpq, rfl⟩ : ∃ p q, p ≤ q ∧ I = Icc p q := by
      have h := eq_Icc_of_connected_compact ⟨hne, hc.isPreconnected⟩ hI
      refine ⟨_, _, ?_, h⟩
      obtain ⟨x, hx⟩ := hne
      rw [h] at hx
      exact hx.1.trans hx.2
    have : {s : ℝ | 0 ≤ s ∧ ∃ u, u ∈ Icc p q ∧ u + s ∈ Icc p q} = Icc 0 (q - p) := by
      ext s
      simp only [mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨h0, u, ⟨h1, h2⟩, h3, h4⟩
        exact ⟨h0, by linarith⟩
      · rintro ⟨h0, h1⟩
        exact ⟨h0, p, ⟨le_rfl, hpq⟩, by linarith, by linarith⟩
    rw [this, Real.volume_Icc, Real.volume_Icc, sub_zero]

/-- The projection of a closed set along a compact set is closed. -/
lemma isClosed_exists {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {K : Set X}
    (hK : IsCompact K) {C : Set (X × Y)} (hC : IsClosed C) :
    IsClosed {y : Y | ∃ x ∈ K, (x, y) ∈ C} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have h : IsClosed ((fun p : K × Y ↦ ((p.1 : X), p.2)) ⁻¹' C) :=
    hC.preimage (by fun_prop)
  have h2 := isClosedMap_snd_of_compactSpace _ h
  convert h2 using 1
  ext y
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The part of the box `|w_j| ≤ a_j` where `x − Σ w_j ℓ_j ∈ S`. -/
def part {n : ℕ} (a : Fin n → ℝ) (ℓ : Fin n → E) (S : Set E) (x : E) : Set (Fin n → ℝ) :=
  {w | (∀ j, |w j| ≤ a j) ∧ x - ∑ j, w j • ℓ j ∈ S}

/-- The points `y` for which `{u ∈ [−a, a] : y − u ℓ ∈ S}` contains `u` and `u + s` for some `u`. -/
def shift (a : ℝ) (ℓ : E) (S : Set E) (s : ℝ) : Set E :=
  {y | ∃ u ∈ Icc (-a) a, u + s ∈ Icc (-a) a ∧ y - u • ℓ ∈ S ∧ y - (u + s) • ℓ ∈ S}

lemma shift_convex {a : ℝ} {ℓ : E} {S : Set E} (hS : Convex ℝ S) (s : ℝ) :
    Convex ℝ (shift a ℓ S s) := by
  rintro y ⟨u, hu, hus, h1, h2⟩ z ⟨v, hv, hvs, h3, h4⟩ α β hα hβ hαβ
  refine ⟨α * u + β * v, ?_, ?_, ?_, ?_⟩
  · simpa using convex_Icc (-a) a hu hv hα hβ hαβ
  · have := convex_Icc (-a) a hus hvs hα hβ hαβ
    simp only [smul_eq_mul] at this
    convert this using 1
    linear_combination (-s) * hαβ
  · convert hS h1 h3 hα hβ hαβ using 1
    module
  · convert hS h2 h4 hα hβ hαβ using 1
    rw [show α * u + β * v + s = α * (u + s) + β * (v + s) by linear_combination (-s) * hαβ]
    module

lemma shift_symm {a : ℝ} {ℓ : E} {S : Set E} (hS : ∀ y ∈ S, -y ∈ S) (s : ℝ) :
    ∀ y ∈ shift a ℓ S s, -y ∈ shift a ℓ S s := by
  rintro y ⟨u, hu, hus, h1, h2⟩
  simp only [mem_Icc] at hu hus
  refine ⟨-(u + s), ⟨by linarith [hus.2], by linarith [hus.1]⟩,
    ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_, ?_⟩
  · convert hS _ h2 using 1
    module
  · convert hS _ h1 using 1
    module

lemma shift_joint_closed {a : ℝ} {ℓ : E} {S : Set E} (hS : IsClosed S) :
    IsClosed {p : ℝ × E | p.2 ∈ shift a ℓ S p.1} := by
  refine isClosed_exists (C := {q : ℝ × (ℝ × E) | q.1 + q.2.1 ∈ Icc (-a) a ∧
    q.2.2 - q.1 • ℓ ∈ S ∧ q.2.2 - (q.1 + q.2.1) • ℓ ∈ S}) isCompact_Icc ?_
  exact (isClosed_Icc.preimage (by fun_prop)).inter
    ((hS.preimage (by fun_prop)).inter (hS.preimage (by fun_prop)))

lemma shift_closed {a : ℝ} {ℓ : E} {S : Set E} (hS : IsClosed S) (s : ℝ) :
    IsClosed (shift a ℓ S s) :=
  (shift_joint_closed (a := a) (ℓ := ℓ) hS).preimage (f := fun y : E ↦ (s, y)) (by fun_prop)

lemma box_closed {n : ℕ} (a : Fin n → ℝ) : IsClosed {w : Fin n → ℝ | ∀ j, |w j| ≤ a j} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun j ↦ isClosed_le (by fun_prop) continuous_const

/-- Integrate out the first coordinate. -/
lemma volume_part_succ {n : ℕ} (a : Fin (n + 1) → ℝ) (ℓ : Fin (n + 1) → E) {S : Set E}
    (hS : IsClosed S) (hc : Convex ℝ S) (x : E) :
    volume (part a ℓ S x) = ∫⁻ s in Ici (0 : ℝ),
      volume (part (fun j ↦ a j.succ) (fun j ↦ ℓ j.succ) (shift (a 0) (ℓ 0) S s) x) := by
  set a' : Fin n → ℝ := fun j ↦ a j.succ
  set ℓ' : Fin n → E := fun j ↦ ℓ j.succ
  set y : (Fin n → ℝ) → E := fun w ↦ x - ∑ j, w j • ℓ' j with hy
  have hyc : Continuous y := by fun_prop
  set P : Set (ℝ × (Fin n → ℝ)) :=
    {p | p.1 ∈ Icc (-a 0) (a 0) ∧ (∀ j, |p.2 j| ≤ a' j) ∧ y p.2 - p.1 • ℓ 0 ∈ S} with hP
  have hPm : MeasurableSet P := by
    refine ((isClosed_Icc.preimage continuous_fst).inter
      (((box_closed a').preimage continuous_snd).inter (hS.preimage ?_))).measurableSet
    fun_prop
  set Q : Set (ℝ × (Fin n → ℝ)) :=
    {p | 0 ≤ p.1 ∧ (∀ j, |p.2 j| ≤ a' j) ∧ y p.2 ∈ shift (a 0) (ℓ 0) S p.1} with hQ
  have hQm : MeasurableSet Q := by
    refine ((isClosed_le continuous_const continuous_fst).inter
      (((box_closed a').preimage continuous_snd).inter
        ((shift_joint_closed (a := a 0) (ℓ := ℓ 0) hS).preimage
          (f := fun p : ℝ × (Fin n → ℝ) ↦ (p.1, y p.2)) ?_))).measurableSet
    fun_prop
  have e := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have h1 : volume (part a ℓ S x) = volume P := by
    rw [← e.measure_preimage hPm.nullMeasurableSet]
    congr 1
    ext w
    simp only [part, hP, hy, mem_ofPred_eq, mem_preimage, Fin.forall_fin_succ, Fin.sum_univ_succ,
      MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_zero, Fin.consEquiv_symm_apply,
      Fin.tail, abs_le, mem_Icc, a', ℓ', and_assoc]
    rw [sub_sub, add_comm (∑ j : Fin n, w j.succ • ℓ j.succ)]
  have h2 : volume P = volume Q := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hPm, Measure.prod_apply_symm hQm]
    congr 1
    funext w
    by_cases hw : ∀ j, |w j| ≤ a' j
    · have hI : IsCompact {u : ℝ | u ∈ Icc (-a 0) (a 0) ∧ y w - u • ℓ 0 ∈ S} :=
        isCompact_Icc.inter_right (hS.preimage (by fun_prop))
      have hIc : Convex ℝ {u : ℝ | u ∈ Icc (-a 0) (a 0) ∧ y w - u • ℓ 0 ∈ S} := by
        rintro u ⟨hu, h3⟩ v ⟨hv, h4⟩ α β hα hβ hαβ
        refine ⟨convex_Icc _ _ hu hv hα hβ hαβ, ?_⟩
        convert hc h3 h4 hα hβ hαβ using 1
        obtain rfl : β = 1 - α := by linarith
        rw [smul_eq_mul, smul_eq_mul]
        module
      convert volume_interval hI hIc using 2
      · ext u; simp [hP, hw]
      · ext s
        simp only [hQ, mem_preimage, mem_ofPred_eq, shift]
        constructor
        · rintro ⟨h0, -, u, hu, hus, h3, h4⟩
          exact ⟨h0, u, ⟨hu, h3⟩, hus, h4⟩
        · rintro ⟨h0, u, ⟨hu, h3⟩, hus, h4⟩
          exact ⟨h0, hw, u, hu, hus, h3, h4⟩
    · have e1 : (fun u : ℝ ↦ (u, w)) ⁻¹' P = ∅ := by
        ext u; simp only [hP, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h ↦ hw h.2.1
      have e2 : (fun u : ℝ ↦ (u, w)) ⁻¹' Q = ∅ := by
        ext u; simp only [hQ, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h ↦ hw h.2.1
      rw [e1, e2]
  rw [h1, h2, Measure.volume_eq_prod, Measure.prod_apply hQm,
    ← lintegral_indicator measurableSet_Ici]
  congr 1
  funext s
  by_cases hs : 0 ≤ s
  · rw [indicator_of_mem (mem_Ici.mpr hs)]
    congr 1
    ext w
    simp [hQ, part, hs, hy]
  · rw [indicator_of_notMem (by simpa using hs)]
    convert measure_empty (μ := volume)
    ext w
    simp [hQ, hs]

/-- `vol{w ∈ box : x − Σ w_j ℓ_j ∈ S}` does not decrease when `x` moves towards `0`, for `S`
closed, convex and symmetric. -/
theorem volume_mono_ray {n : ℕ} (a : Fin n → ℝ) (ℓ : Fin n → E) {S : Set E}
    (hS : IsClosed S) (hc : Convex ℝ S) (hsymm : ∀ y ∈ S, -y ∈ S) (x : E) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    volume (part a ℓ S x) ≤ volume (part a ℓ S (t • x)) := by
  induction n generalizing S with
  | zero =>
    refine measure_mono fun w hw ↦ ⟨hw.1, ?_⟩
    have hx : x ∈ S := by simpa [part] using hw.2
    have h := hc hx (hsymm x hx) (a := (1 + t) / 2) (b := (1 - t) / 2) (by linarith) (by linarith)
      (by ring)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    convert h using 1
    module
  | succ n ih =>
    rw [volume_part_succ a ℓ hS hc, volume_part_succ a ℓ hS hc]
    exact lintegral_mono fun s ↦ ih _ _ (shift_closed hS s) (shift_convex hc s)
      (shift_symm hsymm s)

/-- Scaling of an integral over a ball. -/
lemma lintegral_ball_scale [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (G : E → ENNReal) {r R : ℝ} (hr : 0 < r)
    (hR : 0 < R) :
    ∫⁻ x in Metric.closedBall 0 r, G x ∂μ = ENNReal.ofReal ((r / R) ^ Module.finrank ℝ E) *
      ∫⁻ x in Metric.closedBall 0 R, G ((r / R) • x) ∂μ := by
  set c := r / R with hc
  have hc0 : 0 < c := div_pos hr hR
  set e : E ≃ᵐ E := (Homeomorph.smulOfNeZero c hc0.ne').toMeasurableEquiv with he
  have hmap : μ = ENNReal.ofReal (c ^ Module.finrank ℝ E) • Measure.map e μ := by
    have : Measure.map e μ = ENNReal.ofReal |(c ^ Module.finrank ℝ E)⁻¹| • μ :=
      Measure.map_addHaar_smul μ hc0.ne'
    rw [this, smul_smul, ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_smul]
  conv_lhs => rw [hmap]
  rw [Measure.restrict_smul, lintegral_smul_measure, MeasurableEquiv.restrict_map,
    lintegral_map_equiv, smul_eq_mul]
  congr 3
  ext x
  simp only [he, mem_preimage, Metric.mem_closedBall, dist_zero_right,
    Homeomorph.toMeasurableEquiv_coe, Homeomorph.smulOfNeZero_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc0]
  rw [hc, div_mul_eq_mul_div, div_le_iff₀ hR, mul_le_mul_iff_right₀ hr]


section Smoothing

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- Fubini for the integral of `vol(part a ℓ (ball δ) x)` over a ball. -/
lemma lintegral_part {n : ℕ} (a : Fin n → ℝ) (ℓ : Fin n → E) (δ ρ : ℝ) :
    ∫⁻ x in Metric.closedBall 0 ρ, volume (part a ℓ (Metric.closedBall 0 δ) x) ∂μ =
      ∫⁻ w : Fin n → ℝ, μ {x | ‖x‖ ≤ ρ ∧ (∀ j, |w j| ≤ a j) ∧ ‖x - ∑ j, w j • ℓ j‖ ≤ δ} := by
  set Z : Set (E × (Fin n → ℝ)) :=
    {p | ‖p.1‖ ≤ ρ ∧ (∀ j, |p.2 j| ≤ a j) ∧ ‖p.1 - ∑ j, p.2 j • ℓ j‖ ≤ δ} with hZ
  have hZm : MeasurableSet Z := by
    have h1 : IsClosed {p : E × (Fin n → ℝ) | ‖p.1‖ ≤ ρ} :=
      isClosed_le (by fun_prop) continuous_const
    have h2 : IsClosed {p : E × (Fin n → ℝ) | ‖p.1 - ∑ j, p.2 j • ℓ j‖ ≤ δ} :=
      isClosed_le (by fun_prop) continuous_const
    exact (h1.inter (((box_closed a).preimage continuous_snd).inter h2)).measurableSet
  have h := Measure.prod_apply_symm (μ := μ) (ν := (volume : Measure (Fin n → ℝ))) hZm
  rw [Measure.prod_apply hZm] at h
  refine Eq.trans ?_ h
  rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
  congr 1
  funext x
  by_cases hx : ‖x‖ ≤ ρ
  · rw [indicator_of_mem (by simpa using hx)]
    congr 1
    ext w
    simp [hZ, part, hx]
  · rw [indicator_of_notMem (by simpa using hx)]
    symm
    convert measure_empty (μ := volume)
    ext w
    simp [hZ, hx]

include μ in
/-- The smoothed form, with a ball of radius `δ`. -/
lemma volume_small_smooth {n : ℕ} (a : Fin n → ℝ) (ℓ : Fin n → E) {r R δ : ℝ} (hδ : 0 < δ)
    (hr : 0 < r) (hrR : r ≤ R + δ)
    (hR : ∀ w : Fin n → ℝ, (∀ j, |w j| ≤ a j) → ‖∑ j, w j • ℓ j‖ ≤ R) :
    ENNReal.ofReal ((r / (R + δ)) ^ Module.finrank ℝ E) *
        volume {w : Fin n → ℝ | ∀ j, |w j| ≤ a j} ≤
      volume {w : Fin n → ℝ | (∀ j, |w j| ≤ a j) ∧ ‖∑ j, w j • ℓ j‖ ≤ r + δ} := by
  set D : Set E := Metric.closedBall 0 δ
  set B : Set (Fin n → ℝ) := {w | ∀ j, |w j| ≤ a j}
  set V : Set (Fin n → ℝ) := {w | (∀ j, |w j| ≤ a j) ∧ ‖∑ j, w j • ℓ j‖ ≤ r + δ}
  have hD0 : μ D ≠ 0 := (Metric.measure_closedBall_pos μ 0 hδ).ne'
  have hDt : μ D ≠ ⊤ := measure_closedBall_lt_top.ne
  have hRδ : 0 < R + δ := hr.trans_le hrR
  have hBm : MeasurableSet B := (box_closed a).measurableSet
  have hVc : IsClosed {w : Fin n → ℝ | ‖∑ j, w j • ℓ j‖ ≤ r + δ} :=
    isClosed_le (by fun_prop) continuous_const
  have hVm : MeasurableSet V := ((box_closed a).inter hVc).measurableSet
  -- upper bound for the integral over the ball of radius `r`
  have hup : ∫⁻ x in Metric.closedBall 0 r, volume (part a ℓ D x) ∂μ ≤ μ D * volume V := by
    rw [lintegral_part, ← lintegral_indicator_const hVm]
    refine lintegral_mono fun w ↦ ?_
    by_cases hw : w ∈ V
    · rw [indicator_of_mem hw, ← Measure.addHaar_closedBall_center μ (∑ j, w j • ℓ j) δ]
      refine measure_mono fun x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hx.2.2
    · rw [indicator_of_notMem hw, nonpos_iff_eq_zero]
      have he : {x : E | ‖x‖ ≤ r ∧ (∀ j, |w j| ≤ a j) ∧ ‖x - ∑ j, w j • ℓ j‖ ≤ δ} ⊆ ∅ := by
        refine fun x hx ↦ hw ⟨hx.2.1, ?_⟩
        calc ‖∑ j, w j • ℓ j‖ = ‖x - (x - ∑ j, w j • ℓ j)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x‖ + ‖x - ∑ j, w j • ℓ j‖ := norm_sub_le _ _
          _ ≤ r + δ := add_le_add hx.1 hx.2.2
      exact measure_mono_null he measure_empty
  -- lower bound for the integral over the ball of radius `R + δ`
  have hlow : μ D * volume B ≤
      ∫⁻ x in Metric.closedBall 0 (R + δ), volume (part a ℓ D x) ∂μ := by
    rw [lintegral_part, ← lintegral_indicator_const hBm]
    refine lintegral_mono fun w ↦ ?_
    by_cases hw : w ∈ B
    · rw [indicator_of_mem hw, ← Measure.addHaar_closedBall_center μ (∑ j, w j • ℓ j) δ]
      refine measure_mono fun x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      refine ⟨?_, hw, hx⟩
      calc ‖x‖ = ‖∑ j, w j • ℓ j + (x - ∑ j, w j • ℓ j)‖ := by rw [add_sub_cancel]
        _ ≤ ‖∑ j, w j • ℓ j‖ + ‖x - ∑ j, w j • ℓ j‖ := norm_add_le _ _
        _ ≤ R + δ := add_le_add (hR w hw) hx
    · rw [indicator_of_notMem hw]
      exact bot_le
  have hmono : ∫⁻ x in Metric.closedBall 0 (R + δ), volume (part a ℓ D x) ∂μ ≤
      ∫⁻ x in Metric.closedBall 0 (R + δ), volume (part a ℓ D ((r / (R + δ)) • x)) ∂μ :=
    lintegral_mono fun x ↦ volume_mono_ray a ℓ Metric.isClosed_closedBall (convex_closedBall 0 δ)
      (fun y hy ↦ by simpa [D] using hy) x (by positivity) ((div_le_one hRδ).mpr hrR)
  have key : μ D * (ENNReal.ofReal ((r / (R + δ)) ^ Module.finrank ℝ E) * volume B) ≤
      μ D * volume V := by
    calc μ D * (ENNReal.ofReal ((r / (R + δ)) ^ Module.finrank ℝ E) * volume B)
        = ENNReal.ofReal ((r / (R + δ)) ^ Module.finrank ℝ E) * (μ D * volume B) := by ring
      _ ≤ ENNReal.ofReal ((r / (R + δ)) ^ Module.finrank ℝ E) *
          ∫⁻ x in Metric.closedBall 0 (R + δ), volume (part a ℓ D ((r / (R + δ)) • x)) ∂μ := by
        gcongr
        exact hlow.trans hmono
      _ = ∫⁻ x in Metric.closedBall 0 r, volume (part a ℓ D x) ∂μ :=
        (lintegral_ball_scale μ (fun x ↦ volume (part a ℓ D x)) hr hRδ).symm
      _ ≤ _ := hup
  exact (ENNReal.mul_le_mul_iff_right hD0 hDt).mp key

include μ in
/-- If `‖Σ w_j ℓ_j‖ ≤ R` on the box `|w_j| ≤ a_j`, then the part of the box where it is at most
`r ≤ R` has at least `(r/R)^m` of the volume, `m = dim E`. -/
theorem volume_small_ge {n : ℕ} (a : Fin n → ℝ) (ℓ : Fin n → E) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R)
    (hR : ∀ w : Fin n → ℝ, (∀ j, |w j| ≤ a j) → ‖∑ j, w j • ℓ j‖ ≤ R) :
    ENNReal.ofReal ((r / R) ^ Module.finrank ℝ E) *
        volume {w : Fin n → ℝ | ∀ j, |w j| ≤ a j} ≤
      volume {w : Fin n → ℝ | (∀ j, |w j| ≤ a j) ∧ ‖∑ j, w j • ℓ j‖ ≤ r} := by
  have hR0 : 0 < R := hr.trans_le hrR
  have hBt : volume {w : Fin n → ℝ | ∀ j, |w j| ≤ a j} ≠ ⊤ := by
    have : {w : Fin n → ℝ | ∀ j, |w j| ≤ a j} = Icc (-a) a := by
      ext w
      simp only [mem_ofPred_eq, abs_le, forall_and, mem_Icc, Pi.le_def, Pi.neg_apply]
    rw [this]
    exact isCompact_Icc.measure_lt_top.ne
  have hlim : Tendsto (fun δ : ℝ ↦ ((r - δ) / (R + δ)) ^ Module.finrank ℝ E) (𝓝[>] 0)
      (𝓝 ((r / R) ^ Module.finrank ℝ E)) := by
    have c1 : Continuous fun δ : ℝ ↦ r - δ := by fun_prop
    have c2 : Continuous fun δ : ℝ ↦ R + δ := by fun_prop
    have hne : R + (0 : ℝ) ≠ 0 := by simpa using hR0.ne'
    have : ContinuousAt (fun δ : ℝ ↦ ((r - δ) / (R + δ)) ^ Module.finrank ℝ E) 0 :=
      (c1.continuousAt.div c2.continuousAt hne).pow _
    have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h
  refine le_of_tendsto (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hlim) (Or.inr hBt)) ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
  have h := volume_small_smooth μ a ℓ hδ.1 (r := r - δ) (by linarith [hδ.2]) (by linarith [hδ.1])
    hR
  simpa using h

end Smoothing

/-- The volume of the box `|w_j| ≤ L / (2 A_j)`. -/
lemma volume_box {n : ℕ} (A : Fin n → ℝ) (hA : ∀ j, 0 < A j) {L : ℝ} (hL : 0 < L) :
    volume {w : Fin n → ℝ | ∀ j, |w j| ≤ L / (2 * A j)} =
      ENNReal.ofReal (L ^ n / ∏ j, A j) := by
  have : {w : Fin n → ℝ | ∀ j, |w j| ≤ L / (2 * A j)} =
      Icc (fun j ↦ -(L / (2 * A j))) (fun j ↦ L / (2 * A j)) := by
    ext w
    simp only [mem_ofPred_eq, abs_le, forall_and, mem_Icc, Pi.le_def]
  have hterm : ∀ j, L / (2 * A j) - -(L / (2 * A j)) = L / A j := fun j ↦ by
    have := (hA j).ne'
    field_simp
    ring
  rw [this, Real.volume_Icc_pi, ← ENNReal.ofReal_prod_of_nonneg]
  · simp only [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · intro j _
    have := hA j
    rw [hterm]
    positivity

/-- `‖Σ w_j ℓ_j‖ ≤ n L / 2` on the box `|w_j| ≤ L / (2 A_j)`, if `‖ℓ_j‖ ≤ A_j`. -/
lemma norm_sum_le_box {n : ℕ} (ℓ : Fin n → E) (A : Fin n → ℝ) (hA : ∀ j, 0 < A j)
    (hℓA : ∀ j, ‖ℓ j‖ ≤ A j) {L : ℝ} (w : Fin n → ℝ)
    (hw : ∀ j, |w j| ≤ L / (2 * A j)) : ‖∑ j, w j • ℓ j‖ ≤ (n : ℝ) / 2 * L := by
  calc ‖∑ j, w j • ℓ j‖ ≤ ∑ j, ‖w j • ℓ j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, L / 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      calc |w j| * ‖ℓ j‖ ≤ L / (2 * A j) * A j :=
            mul_le_mul (hw j) (hℓA j) (norm_nonneg _) ((abs_nonneg _).trans (hw j))
        _ = L / 2 := by have := (hA j).ne'; field_simp
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The bound of [1] Lemma 5.1 for a linear map to a real space of dimension `m`. -/
theorem volume_small_box [FiniteDimensional ℝ E] {n : ℕ} (hn : 0 < n) (ℓ : Fin n → E)
    (A : Fin n → ℝ) (hA : ∀ j, 0 < A j) (hℓA : ∀ j, ‖ℓ j‖ ≤ A j) {L η : ℝ} (hL : 0 < L)
    (hη : 2 / (n : ℝ) ≤ η) :
    ENNReal.ofReal (((n : ℝ) / 2 * η)⁻¹ ^ Module.finrank ℝ E * (L ^ n / ∏ j, A j)) ≤
      volume {w : Fin n → ℝ | (∀ j, |w j| ≤ L / (2 * A j)) ∧ ‖∑ j, w j • ℓ j‖ ≤ L / η} := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hη0 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hP : 0 < ∏ j, A j := Finset.prod_pos fun j _ ↦ hA j
  have hrR : L / η ≤ (n : ℝ) / 2 * L := by
    rw [div_le_iff₀ hη0]
    rw [div_le_iff₀ hn0] at hη
    nlinarith
  have h := volume_small_ge (MeasureTheory.Measure.addHaar : Measure E)
    (fun j ↦ L / (2 * A j)) ℓ (by positivity) hrR (norm_sum_le_box ℓ A hA hℓA)
  have hratio : L / η / ((n : ℝ) / 2 * L) = ((n : ℝ) / 2 * η)⁻¹ := by field_simp
  rwa [volume_box A hA hL, ← ENNReal.ofReal_mul (by positivity), hratio] at h

end Matveev.SectionVolume
