module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Interpolation with exact zeros ([M] §16, the case `J₂ = 0`)

Blueprint M6c4b. Let `G` be entire with zeros of order at least `m` at each point of a finite set
`Z`, and `Q(ζ) = ∏_{a∈Z} (ζ − a)^m`. Then `G = Q·g` with `g` entire (`exists_eq_prodPow_mul`),
and by the maximum modulus principle for `g`:

if `|G(ζ)| ≤ M|Q(ζ)|` on the circle `|ζ| = R` (with `|a| < R` for `a ∈ Z`), then
`|G(z)| ≤ M|Q(z)|` for `|z| ≤ R`        (`norm_le_of_exact_zeros`).

With `M = max_{|ζ|=R} |G(ζ)/Q(ζ)|` this is `|G(z)| ≤ max_{|ζ|=R} |Q(z)/Q(ζ)| |G(ζ)|`, [M]'s
interpolation (16.1) when `J₂ = 0`, without the factor `R/(R − |z|)`. Together with Lemma 16.1
(`norm_apP_le`) it loses nothing per zero, which (17.7) needs.
-/

@[expose] public section

open Complex Metric Set Filter Topology

namespace Matveev

/-- Factor one zero: if `f` is entire with order `≥ n` at `a`, then `f = (z − a)ⁿ g` with `g`
entire. -/
lemma exists_eq_pow_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a : ℂ} {n : ℕ}
    (hn : (n : ℕ∞) ≤ analyticOrderAt f a) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = (z - a) ^ n * g z := by
  classical
  have hfa : AnalyticAt ℂ f a := hf.analyticAt a
  obtain ⟨g₀, hg₀, hev⟩ := (natCast_le_analyticOrderAt hfa).mp hn
  set g : ℂ → ℂ := fun z ↦ if z = a then g₀ a else f z / (z - a) ^ n with hg
  have hfg : ∀ z, f z = (z - a) ^ n * g z := by
    intro z
    by_cases hz : z = a
    · subst hz
      have := hev.self_of_nhds
      simp only [smul_eq_mul] at this
      rw [this]
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp [hg]
      · simp [hg, zero_pow hpos.ne']
    · have : (z - a) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
      simp only [hg, hz, ↓reduceIte]
      field_simp
  refine ⟨g, fun z ↦ ?_, hfg⟩
  by_cases hz : z = a
  · subst hz
    -- near `a`, `g = g₀`
    have heq : g =ᶠ[𝓝 z] g₀ := by
      filter_upwards [hev] with w hw
      by_cases hwa : w = z
      · simp [hg, hwa]
      · have : (w - z) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hwa)
        simp only [hg, hwa, ↓reduceIte, smul_eq_mul] at hw ⊢
        rw [hw]; field_simp
    exact (hg₀.differentiableAt).congr_of_eventuallyEq heq
  · -- away from `a`, `g = f/(z − a)ⁿ`
    have heq : g =ᶠ[𝓝 z] fun w ↦ f w / (w - a) ^ n := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [hg, hw]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
    exact (hf z).div ((differentiableAt_id.sub_const a).pow n)
      (pow_ne_zero _ (sub_ne_zero.mpr hz))

/-- `Q(ζ) = ∏_{a∈Z} (ζ − a)^m`. -/
noncomputable def prodPow (Z : Finset ℂ) (m : ℕ) (ζ : ℂ) : ℂ := ∏ a ∈ Z, (ζ - a) ^ m

/-- Factor all the zeros: `G = Q·g` with `g` entire. -/
lemma exists_eq_prodPow_mul {G : ℂ → ℂ} (hG : Differentiable ℂ G) (Z : Finset ℂ) (m : ℕ)
    (hz : ∀ a ∈ Z, (m : ℕ∞) ≤ analyticOrderAt G a) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ ζ, G ζ = prodPow Z m ζ * g ζ := by
  classical
  induction Z using Finset.induction with
  | empty => exact ⟨G, hG, fun ζ ↦ by simp [prodPow]⟩
  | insert b s hb ih =>
    obtain ⟨g, hg, hGg⟩ := ih fun a ha ↦ hz a (Finset.mem_insert_of_mem ha)
    -- the order of `g` at `b` is that of `G`
    have hPb : prodPow s m b ≠ 0 := by
      unfold prodPow
      exact Finset.prod_ne_zero_iff.mpr fun a ha ↦
        pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hb (h ▸ ha))
    have hPan : AnalyticAt ℂ (prodPow s m) b := by
      unfold prodPow
      exact Finset.analyticAt_fun_prod _ fun a _ ↦ (analyticAt_id.sub analyticAt_const).pow m
    have hord : analyticOrderAt G b = analyticOrderAt g b := by
      have hfun : G = prodPow s m * g := funext hGg
      rw [hfun, analyticOrderAt_mul hPan (hg.analyticAt b),
        analyticOrderAt_eq_zero.mpr (Or.inr hPb), zero_add]
    obtain ⟨g', hg', hgg'⟩ := exists_eq_pow_mul hg (hord ▸ hz b (Finset.mem_insert_self b s))
    refine ⟨g', hg', fun ζ ↦ ?_⟩
    rw [hGg, hgg', prodPow, prodPow, Finset.prod_insert hb]
    ring

/-- **Interpolation with exact zeros**: if `|G(ζ)| ≤ M|Q(ζ)|` on `|ζ| = R`, then
`|G(z)| ≤ M|Q(z)|` for `|z| ≤ R`. -/
theorem norm_le_of_exact_zeros {G : ℂ → ℂ} (hG : Differentiable ℂ G) (Z : Finset ℂ) (m : ℕ)
    (hz : ∀ a ∈ Z, (m : ℕ∞) ≤ analyticOrderAt G a) {R M : ℝ} (hR : 0 < R)
    (hZR : ∀ a ∈ Z, ‖a‖ < R) (hM : ∀ ζ : ℂ, ‖ζ‖ = R → ‖G ζ‖ ≤ M * ‖prodPow Z m ζ‖)
    {z : ℂ} (hzR : ‖z‖ ≤ R) : ‖G z‖ ≤ M * ‖prodPow Z m z‖ := by
  obtain ⟨g, hg, hGg⟩ := exists_eq_prodPow_mul hG Z m hz
  have hQ : ∀ ζ : ℂ, ‖ζ‖ = R → prodPow Z m ζ ≠ 0 := by
    intro ζ hζ
    unfold prodPow
    refine Finset.prod_ne_zero_iff.mpr fun a ha ↦ pow_ne_zero _ (sub_ne_zero.mpr ?_)
    rintro rfl; have := hZR ζ ha; linarith
  -- `|g| ≤ M` on the circle, hence on the disc
  have hgC : ∀ ζ ∈ frontier (ball (0 : ℂ) R), ‖g ζ‖ ≤ M := by
    intro ζ hζ
    rw [frontier_ball 0 hR.ne', mem_sphere_zero_iff_norm] at hζ
    have h := hM ζ hζ
    rw [hGg, norm_mul] at h
    have hq : 0 < ‖prodPow Z m ζ‖ := norm_pos_iff.mpr (hQ ζ hζ)
    nlinarith [norm_nonneg (g ζ)]
  have hgz : ‖g z‖ ≤ M :=
    norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg.diffContOnCl hgC
      (by rw [closure_ball 0 hR.ne', mem_closedBall_zero_iff]; exact hzR)
  rw [hGg, norm_mul]
  calc ‖prodPow Z m z‖ * ‖g z‖ ≤ ‖prodPow Z m z‖ * M :=
        mul_le_mul_of_nonneg_left hgz (norm_nonneg _)
    _ = M * ‖prodPow Z m z‖ := mul_comm _ _

end Matveev
