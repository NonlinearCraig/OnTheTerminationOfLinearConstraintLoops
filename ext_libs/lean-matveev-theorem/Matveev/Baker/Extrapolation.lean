module

public import Matveev.Baker.AuxFunction
public import Matveev.OrderOfVanishing
public import Matveev.Schwarz

/-!
# Extrapolation (Baker, Ch. 2, Lemma 4), explicit form

Blueprint B4. Write `Vanishes R T` for "`f_{m₀, m}(r) = 0` for every integer `1 ≤ r ≤ R` and
every `(m₀, m)` of total order `m₀ + Σ_r m_r ≤ T`".

* `norm_f_le_of_vanishing` (analytic half): if `Vanishes R₀ T` and `s + (m₀ + Σ m) ≤ T`, then
  `f_{m₀, m}` has a zero of order at least `s` at each of `1, …, R₀` (by the diagonal chain rule),
  so the Schwarz lemma with multiplicities bounds it on the disc of radius `ρ ≥ R₀`:
  `|f_{m₀, m}(w)| ≤ M (2ρ / (R − ρ))^{R₀ s}` where `M` bounds `f_{m₀, m}` on the disc of radius `R`.
  This replaces Baker's maximum-modulus argument with `F(z) = ∏_k (z − k)^s`.
* `vanishes_step` (Lemma 4, inductive step): if moreover every nonzero value `f_{m₀, m}(l)` with
  `R₀ < l ≤ R₁` is larger than that bound (Baker's Liouville estimate, Lemma 3), then
  `Vanishes R₁ T'`.

Both are exact statements with explicit hypotheses. Checking that Baker's parameters
`R_J = ⌊h^{1 + J/(8n)}⌋`, `S_J = ⌊h²/2^J⌋` satisfy the hypotheses for large `h` is a separate,
purely numerical, step.
-/

@[expose] public section

open Metric

namespace Matveev.Baker.Data

variable {N : ℕ} (D : Data N) (S : Finset (Idx N)) (p : Idx N → ℂ)

/-- `f_{m₀, m}(r) = 0` for all integers `1 ≤ r ≤ R` and all `(m₀, m)` with `m₀ + Σ m ≤ T`. -/
def Vanishes (R T : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ R → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ i, m i ≤ T → D.f S p m₀ m r = 0

variable {D S p}

theorem Vanishes.mono {R T R' T' : ℕ} (h : D.Vanishes S p R T) (hR : R' ≤ R) (hT : T' ≤ T) :
    D.Vanishes S p R' T' :=
  fun r h1 h2 m₀ m hm ↦ h r h1 (h2.trans hR) m₀ m (hm.trans hT)

/-- **Analytic half of Baker's Lemma 4.** If `f_{m'}` vanishes at `1, …, R₀` for all orders
`|m'| ≤ T`, then `f_{m₀, m}` with `s + m₀ + Σ m ≤ T` has zeros of order `≥ s` there, hence for
`|w| ≤ ρ` (with `R₀ ≤ ρ`, `3ρ < R`) it satisfies `|f_{m₀, m}(w)| ≤ M (2ρ/(R − ρ))^{R₀ s}`,
where `M ≥ 1` bounds `|f_{m₀, m}|` on the closed disc of radius `R`. -/
theorem norm_f_le_of_vanishes {R₀ T s : ℕ} (hvan : D.Vanishes S p R₀ T) {m₀ : ℕ}
    {m : Fin N → ℕ} (hm : s + (m₀ + ∑ i, m i) ≤ T) {ρ R M : ℝ} (hρ0 : 0 < ρ)
    (hR₀ρ : (R₀ : ℝ) ≤ ρ) (hρR : 3 * ρ < R) (hM : 1 ≤ M)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) R, ‖D.f S p m₀ m z‖ ≤ M) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖D.f S p m₀ m w‖ ≤ M * (2 * ρ / (R - ρ)) ^ (R₀ * s) := by
  classical
  let Z : Finset ℂ := (Finset.Icc 1 R₀).image (fun r : ℕ ↦ (r : ℂ))
  have hsum : ∑ _z ∈ Z, s = R₀ * s := by
    rw [Finset.sum_const, Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc,
      smul_eq_mul, Nat.add_sub_cancel]
  rw [← hsum]
  have hdiff := D.differentiable_f S p m₀ m
  refine norm_le_of_zeros' hρ0 hρR hM (fun z _ ↦ hdiff.analyticAt z) hbound
    (by simpa using hw) Z ?_ (fun _ ↦ s) ?_
  · intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_Icc] at hr
    rw [mem_closedBall, dist_zero_right, Complex.norm_natCast]
    exact (Nat.cast_le.mpr hr.2).trans hR₀ρ
  · intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_Icc] at hr
    refine natCast_le_analyticOrderAt_of_iteratedDeriv' hdiff fun k hk ↦ ?_
    exact D.iteratedDeriv_f_eq_zero S p (hvan r hr.1 hr.2) k m₀ m (by omega)

/-- **Baker's Lemma 4, inductive step, explicit form.** Suppose `f_{m'}` vanishes at
`1, …, R₀` for all orders `|m'| ≤ T`, and `s + T' ≤ T`. Let `R₀, R₁ ≤ ρ`, `3ρ < R`, and let
`M ≥ 1` bound every `f_{m₀, m}` with `m₀ + Σ m ≤ T'` on the disc of radius `R`. If every nonzero
value `f_{m₀, m}(l)` with `R₀ < l ≤ R₁` and `m₀ + Σ m ≤ T'` exceeds `M (2ρ/(R − ρ))^{R₀ s}` in
absolute value (Baker's Liouville estimate), then `f_{m'}` vanishes at `1, …, R₁` for all orders
`|m'| ≤ T'`. -/
theorem vanishes_step {R₀ R₁ T T' s : ℕ} (hvan : D.Vanishes S p R₀ T) (hs : s + T' ≤ T)
    {ρ R M : ℝ} (hρ0 : 0 < ρ) (hR₀ρ : (R₀ : ℝ) ≤ ρ) (hR₁ρ : (R₁ : ℝ) ≤ ρ) (hρR : 3 * ρ < R)
    (hM : 1 ≤ M)
    (hbound : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ i, m i ≤ T' →
      ∀ z ∈ closedBall (0 : ℂ) R, ‖D.f S p m₀ m z‖ ≤ M)
    (hlower : ∀ l : ℕ, R₀ < l → l ≤ R₁ → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ i, m i ≤ T' →
      D.f S p m₀ m l ≠ 0 → M * (2 * ρ / (R - ρ)) ^ (R₀ * s) < ‖D.f S p m₀ m l‖) :
    D.Vanishes S p R₁ T' := by
  intro l hl1 hlR₁ m₀ m hm
  rcases le_or_gt l R₀ with hlR₀ | hlR₀
  · exact hvan l hl1 hlR₀ m₀ m (by omega)
  by_contra hne
  have hup := norm_f_le_of_vanishes hvan (s := s) (by omega) hρ0 hR₀ρ hρR hM
    (hbound m₀ m hm) (w := l)
    (by rw [Complex.norm_natCast]; exact (Nat.cast_le.mpr hlR₁).trans hR₁ρ)
  exact absurd (hlower l hlR₀ hlR₁ m₀ m hm hne) (not_lt.mpr hup)

/-- **Baker's Lemma 4, the induction.** If `Vanishes (R 0) (T 0)` and each step
`Vanishes (R K) (T K) → Vanishes (R (K+1)) (T (K+1))` holds for `K < J₀` (for instance by
`vanishes_step`), then `Vanishes (R J) (T J)` for every `J ≤ J₀`. -/
theorem vanishes_of_steps (R T : ℕ → ℕ) {J₀ : ℕ} (h0 : D.Vanishes S p (R 0) (T 0))
    (hstep : ∀ K < J₀, D.Vanishes S p (R K) (T K) → D.Vanishes S p (R (K + 1)) (T (K + 1))) :
    ∀ J ≤ J₀, D.Vanishes S p (R J) (T J) := by
  intro J
  induction J with
  | zero => exact fun _ ↦ h0
  | succ K ih => exact fun hK ↦ hstep K (by omega) (ih (by omega))

end Matveev.Baker.Data
