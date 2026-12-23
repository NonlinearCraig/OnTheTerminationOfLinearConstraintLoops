import SLC.Concise.SpectralPositive

/-!
# Leading spectral coefficient of an eventually true guard

The coefficient function below is the unscaled Jordan coefficient
`G (T - λ I)^k P_λ v`. Division by the power of the root accounts for
the exponent `t-k` in the expansion of a row.
-/

noncomputable section

open Filter Finset Topology

namespace SLC.Spectral

/-- The normalized leading sum D(t) at a selected radius and degree. -/
def leading (s : Finset ℂ) (r : ℝ) (k : ℕ) (c : ℂ → ℂ) : ℕ → ℂ :=
  wave s (fun u => u / (r : ℂ)) (fun u => c u / u ^ k)

/-- Scale of the leading Jordan terms, positive for `t ≥ k`. -/
def scale (r : ℝ) (k t : ℕ) : ℝ := r ^ t * (t.choose k : ℝ)

theorem scale_pos {r : ℝ} (hr : 0 < r) {k t : ℕ} (ht : k ≤ t) :
    0 < scale r k t :=
  mul_pos (pow_pos hr _) (Nat.cast_pos.mpr (Nat.choose_pos ht))

variable {s : Finset ℂ} {r : ℝ} {k : ℕ} {c : ℂ → ℂ} {slack : ℕ → ℝ}

/-- The analytic implication in `lem:br-positive`, given the normalized
expansion up to an error tending to zero. The conclusion identifies the
positive real root and the original, unscaled coefficient. -/
theorem leading_positive (hr : 0 < r)
    (hs : ∀ u ∈ s, ‖u‖ = r) (hn : ∃ u ∈ s, c u ≠ 0)
    (hg : ∀ᶠ t in atTop, 0 ≤ slack t)
    (he : Tendsto (fun t => ((slack t / scale r k t : ℝ) : ℂ) - leading s r k c t)
      atTop (𝓝 0)) :
    (r : ℂ) ∈ s ∧ 0 < (c r).re ∧ (c r).im = 0 := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hz : ∀ u ∈ s, ‖u / (r : ℂ)‖ = 1 := by
    intro u hu
    rw [norm_div, hs u hu, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
  have hi : Set.InjOn (fun u : ℂ => u / (r : ℂ)) ↑s := by
    intro u _ v _ h
    exact (div_left_inj' hr').mp h
  have hn' : ∃ u ∈ s, c u / u ^ k ≠ 0 := by
    obtain ⟨u, hu, hc⟩ := hn
    have hu' : u ≠ 0 := norm_pos_iff.mp ((hs u hu).symm ▸ hr)
    exact ⟨u, hu, div_ne_zero hc (pow_ne_zero _ hu')⟩
  have hguard : ∀ᶠ t in atTop, 0 ≤ slack t / scale r k t := by
    filter_upwards [hg, eventually_ge_atTop k] with t ht htk
    exact div_nonneg ht (scale_pos hr htk).le
  obtain ⟨u, hu, hu', hp, him⟩ := frequency_one_pos (z := fun u => u / (r : ℂ))
    (a := fun u => c u / u ^ k) hz hi hn' hguard he
  have hur := (div_eq_one_iff_eq hr').mp hu'
  subst u
  have hpow := pow_pos hr k
  rw [← Complex.ofReal_pow, Complex.div_ofReal_re] at hp
  rw [← Complex.ofReal_pow, Complex.div_ofReal_im] at him
  exact ⟨hu, (div_pos_iff_of_pos_right hpow).mp hp, (div_eq_zero_iff.mp him).resolve_right hpow.ne'⟩

end SLC.Spectral
