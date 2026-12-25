module

public import Matveev.Div18
public import Matveev.Cited.Kummer
set_option linter.unusedSectionVars false

/-!
# Half exponents and distinct classes ([M] Lemma 18.1)

Blueprint M6c5c. For `λ ∈ 𝓜ₙ` put `ω_λ = e^{½λ·ℓ} ∈ ℂ`, a square root of
`σ(ᾱ^λ) = e^{λ·ℓ}`. If `σ(γ)ω_{λ'} = ω_λ` for some `γ ∈ K`, then `γ² = ᾱ^{λ−λ'}`, so
`(λ − λ')/2 ∈ 𝓜ₙ`: `γ` is the required element of `K`, and its logarithms at all places
are half those of `ᾱ^{λ−λ'}` (`half_mem_of_ratio`). So square roots of exponents in distinct
classes of `𝓜ₙ/2𝓜ₙ` have ratios outside `σ(K)`, and (Kummer theory, `kummer_sqrt_indep`)
they are linearly independent over `K`. This is [M] Lemma 18.1, used in (18.3)–(18.4).
-/

@[expose] public section

open Real Finset

namespace Matveev

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

/-- `ω_λ = e^{½λ·ℓ}`. -/
noncomputable def halfRoot (ℓ : ι → ℂ) (t : ι → ℝ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * ∑ j, (t j : ℂ) * ℓ j)

lemma halfRoot_sq (ℓ : ι → ℂ) (t : ι → ℝ) :
    halfRoot ℓ t ^ 2 = Complex.exp (∑ j, (t j : ℂ) * ℓ j) := by
  unfold halfRoot
  rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring

lemma halfRoot_ne_zero (ℓ : ι → ℂ) (t : ι → ℝ) : halfRoot ℓ t ≠ 0 := Complex.exp_ne_zero _

/-- **Distinct classes**: if `ω_λ = σ(γ)ω_{λ'}` with `λ, λ' ∈ 𝓜ₙ`, then `(λ − λ')/2 ∈ 𝓜ₙ`. -/
theorem half_mem_of_ratio (σ : K →+* ℂ) (α : ι → K) (ℓ : ι → ℂ) {t t' : ι → ℝ}
    (ht : t ∈ fracMult σ α ℓ) (ht' : t' ∈ fracMult σ α ℓ) {γ : K}
    (hγ : halfRoot ℓ t = σ γ * halfRoot ℓ t') :
    ((1 / 2 : ℝ) • (t - t')) ∈ fracMult σ α ℓ := by
  have hd : t - t' ∈ fracMult σ α ℓ := sub_mem ht ht'
  obtain ⟨β, hβ0, hβe, hβv⟩ := hd
  have hγ0 : γ ≠ 0 := by
    intro h; rw [h, map_zero, zero_mul] at hγ; exact halfRoot_ne_zero ℓ t hγ
  -- `σ(γ) = e^{½(λ − λ')·ℓ}` and `γ² = β`
  have hσγ : σ γ = Complex.exp (∑ j, ((((1 / 2 : ℝ) • (t - t')) j : ℝ) : ℂ) * ℓ j) := by
    have h1 : σ γ = halfRoot ℓ t / halfRoot ℓ t' := by
      rw [hγ, mul_div_assoc, div_self (halfRoot_ne_zero ℓ t'), mul_one]
    rw [h1]
    unfold halfRoot
    rw [← Complex.exp_sub]; congr 1
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    push_cast; ring
  have hsq : γ ^ 2 = β := by
    apply σ.injective
    rw [map_pow, hσγ, ← hβe, ← Complex.exp_natCast_mul]
    congr 1
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    push_cast; ring
  refine ⟨γ, hγ0, hσγ.symm, fun v ↦ ?_⟩
  have h := hβv v
  rw [← hsq, map_pow, Real.log_pow] at h
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have e : ∑ j, 1 / 2 * (t j - t' j) * Real.log (v (α j)) =
      (1 / 2) * ∑ j, (t - t') j * Real.log (v (α j)) := by
    rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_; simp only [Pi.sub_apply]; ring
  rw [e, ← h]; push_cast; ring

end Matveev
