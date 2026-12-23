import SLC.Concise.SpectralLeading

/-!
# Vanishing of all lower Jordan terms after normalization

This supplies the two comparisons in the lexicographic order
on (absolute value of the root, binomial degree). The case of a
strictly smaller radius also includes the zero root.
-/
noncomputable section

open Filter Finset Topology

namespace SLC.Spectral

/-- One term of the expansion of a row in generalized eigenspaces. -/
def jordanTerm (u : ℂ) (d : ℕ) (c : ℂ) (t : ℕ) : ℂ :=
  (t.choose d : ℂ) * u ^ (t - d) * c

/-- Exact ratio of successive binomial coefficients for all large times. -/
theorem choose_ratio_succ (d : ℕ) :
    Tendsto (fun t : ℕ => (t.choose d : ℝ) / t.choose (d+1)) atTop (𝓝 0) := by
  have hi : Tendsto (fun t : ℕ => ((t - d : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat d))
  have hr : Tendsto (fun t : ℕ => ((d+1 : ℕ) : ℝ) / (t-d : ℕ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hi.const_mul ((d+1 : ℕ) : ℝ)
  refine hr.congr' ?_
  filter_upwards [eventually_ge_atTop (d+1)] with t ht
  have h₁ : ((t-d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt ht).ne'
  have h₂ : (t.choose (d+1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos ht).ne'
  rw [div_eq_div_iff h₁ h₂, mul_comm]
  exact_mod_cast Nat.choose_succ_right_eq t d

/-- A smaller binomial degree is negligible at the same radius. -/
theorem choose_ratio {d k : ℕ} (h : d < k) :
    Tendsto (fun t : ℕ => (t.choose d : ℝ) / t.choose k) atTop (𝓝 0) := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    rcases (Nat.le_of_lt_succ h).eq_or_lt with he | hk
    · subst d
      exact choose_ratio_succ k
    have hm := (ih hk).mul (choose_ratio_succ k)
    rw [zero_mul] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop k] with t ht
    have hc : (t.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos ht).ne'
    exact div_mul_div_cancel₀ hc

variable {r : ℝ} {k d : ℕ} {u : ℂ}

theorem jordanTerm_scale_norm (hr : 0 < r) (c : ℂ) {t : ℕ} (ht : d ≤ t) :
    ‖jordanTerm u d c t / (scale r k t : ℂ)‖ =
    (t.choose d : ℝ) / t.choose k * (‖u‖ / r) ^ (t - d) * (‖c‖ / r ^ d) := by
  have hs : 0 ≤ scale r k t := mul_nonneg (pow_nonneg hr.le _) (Nat.cast_nonneg _)
  have hp : r ^ t = r ^ (t - d) * r ^ d := by rw [← pow_add, Nat.sub_add_cancel ht]
  rw [jordanTerm, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg hs, scale, hp, div_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Every term at a smaller radius decays, regardless of its binomial degree. -/
theorem smaller_radius (k d : ℕ) (c : ℂ) (hu : ‖u‖ < r) :
    Tendsto (fun t => jordanTerm u d c t / (scale r k t : ℂ)) atTop (𝓝 0) := by
  have hr := (norm_nonneg u).trans_lt hu
  have hq : ‖‖u‖ / r‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hr.le), div_lt_one hr]
    exact hu
  have ht := (summable_choose_mul_geometric_of_norm_lt_one d hq).tendsto_atTop_zero
  have he := ht.mul_const (‖c‖ / r ^ d)
  rw [zero_mul] at he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (tendsto_add_atTop_iff_nat d).mp
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ he
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [jordanTerm_scale_norm hr c (Nat.le_add_left d n), Nat.add_sub_cancel]
  have hk : 1 ≤ ((n+d).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (hn.trans (Nat.le_add_right n d))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_self (Nat.cast_nonneg _) hk)
      (pow_nonneg (div_nonneg (norm_nonneg _) hr.le) _))
    (div_nonneg (norm_nonneg _) (pow_nonneg hr.le _))

/-- Every term of the same radius but smaller degree decays. -/
theorem smaller_degree (c : ℂ) (hr : 0 < r) (hu : ‖u‖ = r) (hd : d < k) :
    Tendsto (fun t => jordanTerm u d c t / (scale r k t : ℂ)) atTop (𝓝 0) := by
  have ht := (choose_ratio hd).mul_const (‖c‖ / r ^ d)
  rw [zero_mul] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop d] with n hn
  rw [jordanTerm_scale_norm hr c hn, hu, div_self hr.ne', one_pow, mul_one]

/-- The other primary part, periodic forcing and thresholds can be grouped
into a single polynomially bounded remainder. -/
theorem polynomial_remainder {e : ℕ → ℂ} (k : ℕ) (hr : 1 < r)
    (he : ∃ (C : ℝ) (D : ℕ), ∀ᶠ t in atTop, ‖e t‖ ≤ C * (t : ℝ) ^ D) :
    Tendsto (fun t => e t / (scale r k t : ℂ)) atTop (𝓝 0) := by
  obtain ⟨C, D, hbound⟩ := he
  have hr' := zero_lt_one.trans hr
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one D
    (inv_nonneg.mpr hr'.le) (inv_lt_one_of_one_lt₀ hr)).const_mul C
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ ht
  filter_upwards [hbound, eventually_ge_atTop k] with t hb hk
  have hchoose : 1 ≤ (t.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (scale_pos hr' hk).le, scale,
    ← div_div, inv_pow, ← mul_assoc, ← div_eq_mul_inv]
  exact (div_le_self (div_nonneg (norm_nonneg _) (pow_nonneg hr'.le _)) hchoose).trans
    (div_le_div_of_nonneg_right hb (pow_nonneg hr'.le _))

end SLC.Spectral
