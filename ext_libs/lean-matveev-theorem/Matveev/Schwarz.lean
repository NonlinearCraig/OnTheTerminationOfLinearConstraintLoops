module

public import Mathlib.Analysis.Complex.JensenFormula

/-!
# Schwarz lemma with multiplicities

The analytic input to Baker's extrapolation (blueprint items B4, B5; roadmap M2.1).

If `f` is analytic on `closedBall c R`, `|f| ≤ M` on the sphere of radius `R`, and `f` has zeros
of total multiplicity at least `N` in `closedBall c r` (`r < R`), then

`|f c| ≤ M (r / R)^N`.

We derive this from Mathlib's Jensen inequality `AnalyticOnNhd.sum_divisor_le`, which bounds
the number of zeros. The recentered form `norm_le_of_zeros'` bounds `|f w|` at any point `w`
near the zeros.
-/

@[expose] public section

open Metric Real MeromorphicOn

namespace Matveev

/-- Zeros of prescribed multiplicities in a disc give a lower bound for the sum of the
divisor. -/
lemma sum_le_finsum_divisor {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hfc : f c ≠ 0)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c r) (m : ℂ → ℕ)
    (hm : ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z) :
    ∑ z ∈ s, (m z : ℤ) ≤ ∑ᶠ u, divisor f (closedBall c r) u := by
  classical
  have hc : c ∈ closedBall c r := mem_closedBall_self hr.le
  have hne : ∀ z ∈ closedBall c r, analyticOrderAt f z ≠ ⊤ := fun z hz ↦
    hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c r).isPreconnected hc hz
      (by rw [analyticOrderAt_eq_zero.mpr (Or.inr hfc)]; exact ENat.zero_ne_top)
  have hdiv : ∀ z ∈ s, (m z : ℤ) ≤ divisor f (closedBall c r) z := fun z hz ↦ by
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hne z (hs z hz))
    rw [hf.divisor_apply (hs z hz), ← hk]
    have hmk : m z ≤ k := by exact_mod_cast hk ▸ hm z hz
    simpa using (Nat.cast_le (α := ℤ)).mpr hmk
  have hfin := (divisor f (closedBall c r)).finiteSupport (isCompact_closedBall c r)
  rw [finsum_eq_sum_of_support_subset _ (s := s ∪ hfin.toFinset)
    (fun u hu ↦ by simp [hu])]
  calc ∑ z ∈ s, (m z : ℤ) ≤ ∑ z ∈ s, divisor f (closedBall c r) z := Finset.sum_le_sum hdiv
    _ ≤ ∑ z ∈ s ∪ hfin.toFinset, divisor f (closedBall c r) z :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun u _ _ ↦ by simpa using hf.divisor_nonneg u

/-- **Schwarz lemma with multiplicities.** If `f` is analytic on `closedBall c R`, bounded by
`M ≥ 1` on the sphere of radius `R`, and vanishes to order at least `m z` at each point `z` of
a finite set `s ⊆ closedBall c r` with `0 < r < R`, then `|f c| ≤ M (r/R)^(Σ m z)`. -/
theorem norm_le_of_zeros {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hbound : ∀ z ∈ sphere c R, ‖f z‖ ≤ M)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c r) (m : ℂ → ℕ)
    (hm : ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z) :
    ‖f c‖ ≤ M * (r / R) ^ (∑ z ∈ s, m z) := by
  have hR : 0 < R := hr.trans hrR
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  rcases eq_or_ne (f c) 0 with hfc | hfc
  · rw [hfc, norm_zero]
    positivity
  have hfr : AnalyticOnNhd ℂ f (closedBall c r) := hf.mono (closedBall_subset_closedBall hrR.le)
  have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := r) (R := R) (M := M) (f := f)
    (abs_pos.mpr hr.ne') (by rw [abs_of_pos hr, abs_of_pos hR]; exact hrR) hM
    (by rwa [abs_of_pos hR]) hfc (by rwa [abs_of_pos hR])
  rw [abs_of_pos hr] at hJ
  have hsub := sum_le_finsum_divisor hr hfr hfc s hs m hm
  have hcast : ((∑ z ∈ s, m z : ℕ) : ℝ) ≤ ((∑ᶠ u, divisor f (closedBall c r) u : ℤ) : ℝ) := by
    exact_mod_cast hsub
  have hpos : 0 < log (R / r) := log_pos ((one_lt_div hr).mpr hrR)
  have hfcpos : 0 < ‖f c‖ := norm_pos_iff.mpr hfc
  have hN : ((∑ z ∈ s, m z : ℕ) : ℝ) * log (R / r) ≤ log M - log ‖f c‖ := by
    rw [← log_div hM0.ne' hfcpos.ne']
    exact (le_div_iff₀ hpos).mp (hcast.trans hJ)
  have hrev : log (r / R) = -log (R / r) := by rw [← log_inv, inv_div]
  rw [← log_le_log_iff hfcpos (by positivity), log_mul hM0.ne' (by positivity), log_pow, hrev]
  linarith

/-- **Schwarz lemma with multiplicities, recentered.** If `f` is analytic on `closedBall c R`
and bounded by `M ≥ 1` there, and vanishes to order at least `m z` at each point `z` of a finite
set `s ⊆ closedBall c ρ`, then for every `w ∈ closedBall c ρ` with `3ρ < R`,
`|f w| ≤ M (2ρ / (R − ρ))^(Σ m z)`. -/
theorem norm_le_of_zeros' {f : ℂ → ℂ} {c w : ℂ} {ρ R M : ℝ} (hρ : 0 < ρ) (hρR : 3 * ρ < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hbound : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M) (hw : w ∈ closedBall c ρ)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c ρ) (m : ℂ → ℕ)
    (hm : ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z) :
    ‖f w‖ ≤ M * (2 * ρ / (R - ρ)) ^ (∑ z ∈ s, m z) := by
  have hwc : dist w c ≤ ρ := mem_closedBall.mp hw
  -- The ball around `w` of radius `R - ρ` lies inside the ball around `c` of radius `R`.
  have hsubset : closedBall w (R - ρ) ⊆ closedBall c R := fun z hz ↦ by
    rw [mem_closedBall] at hz ⊢
    linarith [dist_triangle z w c]
  refine norm_le_of_zeros (c := w) (by linarith) (by linarith) hM (hf.mono hsubset)
    (fun z hz ↦ hbound z (hsubset (sphere_subset_closedBall hz))) s (fun z hz ↦ ?_) m hm
  have hzc : dist z c ≤ ρ := mem_closedBall.mp (hs z hz)
  rw [mem_closedBall]
  linarith [dist_triangle z c w, dist_comm w c]

end Matveev
