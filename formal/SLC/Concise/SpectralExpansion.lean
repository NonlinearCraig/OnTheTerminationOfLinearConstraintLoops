import SLC.Concise.SpectralDecay
import Mathlib.Tactic.FieldSimp

/-!
# Eventual guard positivity from the full finite spectral expansion

This proves the implication in `lem:br-positive` for the two sums in
`eq:br-exp`, together with a polynomially bounded remainder. Terms of
larger order may be present in the index set if their coefficients vanish.
-/

noncomputable section

open Filter Finset Topology

namespace SLC.Spectral

variable {r : ℝ} {k n : ℕ} {u : ℂ} {s : Finset ℂ}
  {c : ℂ → ℕ → ℂ} {slack : ℕ → ℝ} {e : ℕ → ℂ}

/-- The scale removes the binomial factor and the exponential growth,
leaving a unit frequency at the selected radius. -/
theorem normalized_top (hr : 0 < r) (hu : ‖u‖ = r) (b : ℂ) {t : ℕ} (ht : k ≤ t) :
    jordanTerm u k b t / (scale r k t : ℂ) =
      b / u ^ k * (u / (r : ℂ)) ^ t := by
  have hc : (t.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos ht).ne'
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hu' : u ≠ 0 := norm_pos_iff.mp (hu.symm ▸ hr)
  have hp : u ^ t = u ^ (t-k) * u ^ k := by rw [← pow_add, Nat.sub_add_cancel ht]
  rw [jordanTerm, scale, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    div_pow, hp]
  field_simp

private theorem sum_errors {ι : Type*} {I : Finset ι} (f g : ι → ℕ → ℂ)
    (h : ∀ i ∈ I, Tendsto (fun t => f i t - g i t) atTop (𝓝 0)) :
    Tendsto (fun t => (∑ i ∈ I, f i t) - ∑ i ∈ I, g i t) atTop (𝓝 0) := by
  simpa only [sum_const_zero, sum_sub_distrib] using
    (tendsto_finset_sum (f := fun i t => f i t - g i t) (a := fun _ => 0) I h)

/-- A whole root block contributes only its selected coefficient. -/
theorem root_block (hr : 0 < r) (hk : k < n)
    (hmax : ∀ d < n, c u d ≠ 0 → ‖u‖ < r ∨ ‖u‖ = r ∧ d ≤ k) :
    Tendsto (fun t =>
      (∑ d ∈ range n, jordanTerm u d (c u d) t / (scale r k t : ℂ)) -
      (if ‖u‖ = r then c u k / u ^ k * (u / (r : ℂ)) ^ t else 0)) atTop (𝓝 0) := by
  let f := fun d t => jordanTerm u d (c u d) t / (scale r k t : ℂ)
  let g := fun (d t : ℕ) => if d = k then
    (if ‖u‖ = r then c u k / u ^ k * (u / (r : ℂ)) ^ t else 0) else 0
  have h : ∀ d ∈ range n, Tendsto (fun t => f d t - g d t) atTop (𝓝 0) := by
    intro d hd
    by_cases htop : ‖u‖ = r ∧ d = k
    · obtain ⟨hu, rfl⟩ := htop
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop d] with t ht
      simp [f, g, hu, normalized_top hr hu _ ht]
    have hg : ∀ t, g d t = 0 := by
      intro t
      by_cases hd' : d = k
      · have hu : ‖u‖ ≠ r := fun h => htop ⟨h, hd'⟩
        simp [g, hu]
      · simp [g, hd']
    simp only [hg, sub_zero]
    by_cases hc : c u d = 0
    · simpa only [f, jordanTerm, hc, mul_zero, zero_div] using
        (tendsto_const_nhds (x := (0 : ℂ)) (f := (atTop : Filter ℕ)))
    rcases hmax d (mem_range.mp hd) hc with hl | ⟨hu, hd'⟩
    · exact smaller_radius k d (c u d) hl
    · exact smaller_degree (c u d) hr hu (hd'.lt_of_ne (fun h => htop ⟨hu, h⟩))
  simpa only [f, g, sum_ite_eq', mem_range, if_pos hk] using sum_errors f g h

/-- `(r,k)` bounds all orders with a nonzero coefficient. -/
def MaxOrder (s : Finset ℂ) (n : ℕ) (c : ℂ → ℕ → ℂ) (r : ℝ) (k : ℕ) : Prop :=
  ∀ u ∈ s, ∀ d < n, c u d ≠ 0 → ‖u‖ < r ∨ ‖u‖ = r ∧ d ≤ k

/-- The complete normalized error tends to zero. -/
theorem normalized_expansion (hr : 1 < r) (hk : k < n) (hmax : MaxOrder s n c r k)
    (hexp : ∀ᶠ t in atTop, (slack t : ℂ) =
      e t + ∑ u ∈ s, ∑ d ∈ range n, jordanTerm u d (c u d) t)
    (he : ∃ (C : ℝ) (D : ℕ), ∀ᶠ t in atTop, ‖e t‖ ≤ C * (t : ℝ) ^ D) :
    Tendsto (fun t => ((slack t / scale r k t : ℝ) : ℂ) -
      leading (s.filter (fun u => ‖u‖ = r)) r k (fun u => c u k) t) atTop (𝓝 0) := by
  have h := sum_errors (I := s)
    (fun u t => ∑ d ∈ range n, jordanTerm u d (c u d) t / (scale r k t : ℂ))
    (fun u t => if ‖u‖ = r then c u k / u ^ k * (u / (r : ℂ)) ^ t else 0)
    (fun u hu => root_block (zero_lt_one.trans hr) hk (hmax u hu))
  have ht := (polynomial_remainder k hr he).add h
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hexp] with t hsl
  rw [Complex.ofReal_div, hsl, add_div, add_sub_assoc, leading, wave, sum_filter]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- The positive-root conclusion of Lemma 72, from the finite generalized
eigenvalue expansion and the growth bound on the remaining terms. -/
theorem positive_of_expansion (hr : 1 < r) (hk : k < n) (hmax : MaxOrder s n c r k)
    (hn : ∃ u ∈ s, ‖u‖ = r ∧ c u k ≠ 0)
    (hexp : ∀ᶠ t in atTop, (slack t : ℂ) =
      e t + ∑ u ∈ s, ∑ d ∈ range n, jordanTerm u d (c u d) t)
    (he : ∃ (C : ℝ) (D : ℕ), ∀ᶠ t in atTop, ‖e t‖ ≤ C * (t : ℝ) ^ D)
    (hg : ∀ᶠ t in atTop, 0 ≤ slack t) :
    (r : ℂ) ∈ s ∧ 0 < (c r k).re ∧ (c r k).im = 0 := by
  obtain ⟨u, hu, hnorm, hn⟩ := hn
  have hp := leading_positive (zero_lt_one.trans hr)
    (fun _ hi => (mem_filter.mp hi).2) ⟨u, mem_filter.mpr ⟨hu, hnorm⟩, hn⟩ hg
    (normalized_expansion hr hk hmax hexp he)
  exact ⟨(mem_filter.mp hp.1).1, hp.2⟩

end SLC.Spectral
