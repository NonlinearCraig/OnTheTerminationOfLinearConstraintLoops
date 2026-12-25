module

public import Matveev.PlaceSum
public import Matveev.FracMult

/-!
# The exponential part `ᾱ^{λx}` of the coefficients (9.8), for `s = 0`

Blueprint M6c3c2, items 3–4. For `μ ∈ 𝓜ₙ = fracMult σ α ℓ`, the number `ᾱ^μ ∈ K` is the
witness of the membership (`expPart`): `exp(Σ μ_j ℓ_j) = σ(ᾱ^μ)` and
`ln v(ᾱ^μ) = Σ μ_j ln v(α_j)` at every absolute value `v`.

For `s = 0`, `l ∈ 𝓛₀` (so `l − v₀ ∈ 𝓜ₙ`) and `x ∈ ℤ`, the exponential part of (9.8) is
`ᾱ^{x(l − v₀)}` (`expVec`). **[M] (15.6)** for `s = 0`: if `𝓛₀` lies in the box
`|l_j| ≤ L/(2A_j)` and `A_j ≥ logHeight₁ α_j`, then `logHeight (ᾱ^{x(l−v₀)})_l ≤ n|x|L`
(`logHeight_expVec_le`). This is the term `(1/D)2^{−s}Ln|x|` of (15.5), after taking `D`-th roots.
-/

@[expose] public section

open Height Real Finset

namespace Matveev

variable {K : Type*} [Field K] (σ : K →+* ℂ) {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)

/-- `ᾱ^μ ∈ K` for `μ ∈ 𝓜ₙ`: the witness of `μ ∈ fracMult σ α ℓ`. -/
noncomputable def expPart {μ : ι → ℝ} (hμ : μ ∈ fracMult σ α ℓ) : K := hμ.choose

variable {σ α ℓ}

lemma expPart_ne_zero {μ : ι → ℝ} (hμ : μ ∈ fracMult σ α ℓ) : expPart σ α ℓ hμ ≠ 0 :=
  hμ.choose_spec.1

lemma expPart_exp {μ : ι → ℝ} (hμ : μ ∈ fracMult σ α ℓ) :
    Complex.exp (∑ j, (μ j : ℂ) * ℓ j) = σ (expPart σ α ℓ hμ) :=
  hμ.choose_spec.2.1

lemma expPart_log {μ : ι → ℝ} (hμ : μ ∈ fracMult σ α ℓ) (v : AbsoluteValue K ℝ) :
    log (v (expPart σ α ℓ hμ)) = ∑ j, μ j * log (v (α j)) :=
  hμ.choose_spec.2.2 v

lemma expPart_congr {μ μ' : ι → ℝ} (e : μ = μ') (hμ : μ ∈ fracMult σ α ℓ)
    (hμ' : μ' ∈ fracMult σ α ℓ) : expPart σ α ℓ hμ = expPart σ α ℓ hμ' := by
  subst e; rfl

variable (σ α ℓ)

/-- The exponential part of (9.8) for `s = 0`: `l ↦ ᾱ^{x(l − v₀)}` on `𝓛₀`. -/
noncomputable def expVec (v₀ : ι → ℝ) (L₀ : Finset (ι → ℝ))
    (hL₀ : ∀ l ∈ L₀, l - v₀ ∈ fracMult σ α ℓ) (x : ℤ) : {l // l ∈ L₀} → K :=
  fun l ↦ expPart σ α ℓ (AddSubgroup.zsmul_mem _ (hL₀ l.1 l.2) x)

variable {σ α ℓ}

/-- **[M] (15.6)**, `s = 0`: `logHeight (ᾱ^{x(l − v₀)})_{l ∈ 𝓛₀} ≤ n|x|L`. -/
theorem logHeight_expVec_le [AdmissibleAbsValues K] (hα : ∀ j, α j ≠ 0) {v₀ : ι → ℝ}
    {L₀ : Finset (ι → ℝ)} (hL₀ : ∀ l ∈ L₀, l - v₀ ∈ fracMult σ α ℓ) (hne : L₀.Nonempty)
    {A : ι → ℝ} (hA : ∀ j, 0 < A j) (hAh : ∀ j, logHeight₁ (α j) ≤ A j) {L : ℝ}
    (hbox : ∀ l ∈ L₀, ∀ j, |l j| ≤ L / (2 * A j)) (x : ℤ) :
    logHeight (expVec σ α ℓ v₀ L₀ hL₀ x) ≤ Fintype.card ι * |(x : ℝ)| * L := by
  have : Nonempty {l // l ∈ L₀} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have h := logHeight_le_of_log_eq α hα (expVec σ α ℓ v₀ L₀ hL₀ x)
    (fun l ↦ expPart_ne_zero _) (fun l j ↦ (x : ℝ) * (l.1 j - v₀ j))
    (fun l v ↦ by
      rw [expVec, expPart_log]
      refine sum_congr rfl fun j _ ↦ ?_
      simp [Pi.smul_apply, Pi.sub_apply, zsmul_eq_mul])
    (fun j ↦ (x : ℝ) * v₀ j) (fun j ↦ |(x : ℝ)| * (L / (2 * A j)))
    (fun l j ↦ by
      rw [show (x : ℝ) * (l.1 j - v₀ j) + x * v₀ j = x * l.1 j by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left (hbox l.1 l.2 j) (abs_nonneg _))
  refine h.trans ?_
  calc ∑ j, |(x : ℝ)| * (L / (2 * A j)) * (2 * logHeight₁ (α j))
      ≤ ∑ j, |(x : ℝ)| * (L / (2 * A j)) * (2 * A j) := by
        refine sum_le_sum fun j _ ↦ ?_
        have h0 : 0 ≤ L / (2 * A j) := (abs_nonneg _).trans (hbox hne.choose hne.choose_spec j)
        have : 0 ≤ |(x : ℝ)| * (L / (2 * A j)) := mul_nonneg (abs_nonneg _) h0
        exact mul_le_mul_of_nonneg_left (by linarith [hAh j]) this
    _ = ∑ _j : ι, |(x : ℝ)| * L := by
        refine sum_congr rfl fun j _ ↦ ?_
        have := (hA j).ne'
        field_simp
    _ = Fintype.card ι * |(x : ℝ)| * L := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

end Matveev
