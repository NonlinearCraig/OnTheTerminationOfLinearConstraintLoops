import SLC.Concise.SpectralMean
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Positive constant coefficient of a leading wave

A finite wave at distinct unit frequencies that approximates an eventually
nonnegative real sequence has a positive constant coefficient, provided
one coefficient is nonzero. This formulation also proves that the constant
coefficient is real, without assuming that the wave is pointwise real.
-/

noncomputable section

open Filter Finset Topology

namespace SLC.Spectral

variable {ι : Type*} {s : Finset ι} {z a : ι → ℂ} {x : ℕ → ℝ}

/-- This defect is twice the negative part when the wave is real. -/
theorem tendsto_defect {f : ℕ → ℂ} (hx : ∀ᶠ t in atTop, 0 ≤ x t)
    (he : Tendsto (fun t => (x t : ℂ) - f t) atTop (𝓝 0)) :
    Tendsto (fun t => ‖f t‖ - (f t).re) atTop (𝓝 0) := by
  have ht : Tendsto (fun t => 2 * ‖(x t : ℂ) - f t‖) atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using he.norm.const_mul 2
  refine squeeze_zero' (Eventually.of_forall (fun t => sub_nonneg.mpr (Complex.re_le_norm _))) ?_ ht
  filter_upwards [hx] with t hxt
  have h₁ := norm_sub_le (x t : ℂ) ((x t : ℂ) - f t)
  rw [sub_sub_cancel, Complex.norm_real, Real.norm_of_nonneg hxt] at h₁
  have h₂ := Complex.re_le_norm ((x t : ℂ) - f t)
  rw [Complex.sub_re, Complex.ofReal_re] at h₂
  linarith

/-- In the limit, averaging the norm gives the same answer as averaging
the real part. -/
theorem rmean_norm (hz : ∀ i ∈ s, ‖z i‖ = 1)
    (hx : ∀ᶠ t in atTop, 0 ≤ x t)
    (he : Tendsto (fun t => (x t : ℂ) - wave s z a t) atTop (𝓝 0)) :
    Tendsto (rmean (fun t => ‖wave s z a t‖)) atTop (𝓝 (constantTerm s z a).re) := by
  have h := ((tendsto_defect hx he).cesaro).add (rmean_wave a hz)
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall (fun n => ?_))
  simp only [rmean, sum_sub_distrib, mul_sub, sub_add_cancel]

theorem constantTerm_real (hz : ∀ i ∈ s, ‖z i‖ = 1)
    (he : Tendsto (fun t => (x t : ℂ) - wave s z a t) atTop (𝓝 0)) :
    (constantTerm s z a).im = 0 := by
  have hi : Tendsto (fun t => (wave s z a t).im) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.sub_im, Complex.ofReal_im,
      Complex.zero_im, zero_sub, neg_neg, neg_zero] using
      (Complex.continuous_im.continuousAt.tendsto.comp he).neg
  have hm : Tendsto (rmean (fun t => (wave s z a t).im)) atTop (𝓝 (constantTerm s z a).im) := by
    simpa only [Function.comp_def, mean_im] using
      Complex.continuous_im.continuousAt.tendsto.comp (mean_wave a hz)
  exact tendsto_nhds_unique hm hi.cesaro

/-- The positive mean square forces a strictly positive mean. -/
theorem constantTerm_pos (hz : ∀ i ∈ s, ‖z i‖ = 1) (hinj : Set.InjOn z ↑s)
    (hne : ∃ i ∈ s, a i ≠ 0) (hx : ∀ᶠ t in atTop, 0 ≤ x t)
    (he : Tendsto (fun t => (x t : ℂ) - wave s z a t) atTop (𝓝 0)) :
    0 < (constantTerm s z a).re := by
  let B := ∑ i ∈ s, ‖a i‖
  have hB : 0 ≤ B := sum_nonneg (fun _ _ => norm_nonneg _)
  have hEnergy : 0 < ∑ i ∈ s, ‖a i‖ ^ 2 := by
    obtain ⟨i, hi, hn⟩ := hne
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, hi, pow_pos (norm_pos_iff.mpr hn) 2⟩
  have hle : (∑ i ∈ s, ‖a i‖ ^ 2) ≤ B * (constantTerm s z a).re := by
    refine le_of_tendsto_of_tendsto' (rmean_square a hz hinj) ((rmean_norm hz hx he).const_mul B)
      (fun n => ?_)
    unfold rmean
    rw [mul_left_comm B]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro t _
    rw [sq]
    exact mul_le_mul_of_nonneg_right (wave_bound a hz t) (norm_nonneg _)
  exact pos_of_mul_pos_right (hEnergy.trans_le hle) hB

/-- A nonvanishing leading wave has a positive real coefficient at frequency one. -/
theorem frequency_one_pos (hz : ∀ i ∈ s, ‖z i‖ = 1) (hinj : Set.InjOn z ↑s)
    (hne : ∃ i ∈ s, a i ≠ 0) (hx : ∀ᶠ t in atTop, 0 ≤ x t)
    (he : Tendsto (fun t => (x t : ℂ) - wave s z a t) atTop (𝓝 0)) :
    ∃ i ∈ s, z i = 1 ∧ 0 < (a i).re ∧ (a i).im = 0 := by
  classical
  have hp := constantTerm_pos hz hinj hne hx he
  obtain ⟨i, hi, hu⟩ : ∃ i ∈ s, z i = 1 := by
    by_contra! ha
    have hc : constantTerm s z a = 0 := sum_eq_zero (fun j hj => if_neg (ha j hj))
    rw [hc, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  have hc : constantTerm s z a = a i := by
    unfold constantTerm
    rw [sum_eq_single_of_mem i hi, if_pos hu]
    intro j hj hne
    exact if_neg (fun heq => hne (hinj hj hi (heq.trans hu.symm)))
  refine ⟨i, hi, hu, ?_⟩
  rw [← hc]
  exact ⟨hp, constantTerm_real hz he⟩

end SLC.Spectral
