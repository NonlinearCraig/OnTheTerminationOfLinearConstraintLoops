module

public import Matveev.RootField2
public import Matveev.LatBasis
public import Matveev.Kummer18
public import Matveev.ExpPart
set_option linter.unusedSectionVars false

/-!
# The field `K_n` of the half exponents ([M] §18)

Blueprint M6c5d3. Let `e₁, …, e_{n'}` be a `ℤ`-basis of `𝓜ₙ` (`exists_lat_basis`), and let `L` be
`σ(K)(ω_{e₁}, …, ω_{e_{n'}}) ⊆ ℂ`, `ω_e = e^{½e·ℓ}` (`halfField`). Then `[L : ℚ] ≤ 2^{n'}D`
(`finrank_halfField_le`), and for every `t ∈ 𝓜ₙ` there is `h_t ∈ L` with `h_t = ω_t` in `ℂ` and
`h_t² = σ(ᾱ^t)` (`exists_half`). So at every place `w` of `L`,
`ln w(h_t) = ½ Σ_i t_i ln w(α_i)` (`log_half`).
-/

@[expose] public section

open Real Finset IntermediateField Module

namespace Matveev

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The data of a basis of `𝓜ₙ`. -/
structure HalfData (σ : K →+* ℂ) (α : ι → K) (ℓ : ι → ℂ) where
  r : ℕ
  e : Fin r → ι → ℝ
  hr : r ≤ Fintype.card ι
  he : ∀ j, e j ∈ fracMult σ α ℓ
  hspan : ∀ t ∈ fracMult σ α ℓ, ∃ μ : Fin r → ℤ, t = ∑ j, μ j • e j

/-- A basis of `𝓜ₙ` exists when `[𝓜ₙ : ℤⁿ]` is finite. -/
lemma HalfData.exists (σ : K →+* ℂ) (α : ι → K) (ℓ : ι → ℂ)
    (hN : (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0) : Nonempty (HalfData σ α ℓ) := by
  obtain ⟨r, e, hr, he, hspan⟩ := exists_lat_basis (fracMult σ α ℓ) hN
  exact ⟨⟨r, e, hr, he, hspan⟩⟩

namespace HalfData

variable {σ : K →+* ℂ} {α : ι → K} {ℓ : ι → ℂ} (B : HalfData σ α ℓ)

/-- The roots `ω_{e_j}`. -/
noncomputable def ω (j : Fin B.r) : ℂ := halfRoot ℓ (B.e j)

/-- `ϑ_j = ᾱ^{e_j} ∈ K`. -/
noncomputable def ϑ (j : Fin B.r) : K := expPart σ α ℓ (B.he j)

lemma ω_sq (j : Fin B.r) : B.ω j ^ 2 = σ (B.ϑ j) := by
  unfold ω ϑ
  rw [halfRoot_sq, expPart_exp (B.he j)]

/-- **The field `K_n`**: `σ(K)(ω_{e₁}, …, ω_{e_{n'}})`. -/
noncomputable abbrev halfField : IntermediateField ℚ ℂ := rootField σ B.ω

instance numberField_halfField : NumberField B.halfField :=
  numberField_rootField σ B.ω (by norm_num : (0 : ℕ) < 2) B.ω_sq

/-- `[K_n : ℚ] ≤ 2^{n'}D`. -/
lemma finrank_halfField_le : finrank ℚ B.halfField ≤ 2 ^ B.r * finrank ℚ K :=
  finrank_rootField_le_two_pow σ B.ω B.ω_sq

omit [NumberField K] [DecidableEq ι] in
/-- `ω_{Σμ_je_j} = ∏ ω_{e_j}^{μ_j}`. -/
lemma halfRoot_sum (μ : Fin B.r → ℤ) :
    halfRoot ℓ (∑ j, μ j • B.e j) = ∏ j, B.ω j ^ μ j := by
  unfold ω halfRoot
  have : ∀ j, Complex.exp ((1 / 2 : ℂ) * ∑ i, (B.e j i : ℂ) * ℓ i) ^ μ j =
      Complex.exp ((μ j : ℂ) * ((1 / 2 : ℂ) * ∑ i, (B.e j i : ℂ) * ℓ i)) := by
    intro j; rw [← Complex.exp_intCast_mul]
  simp_rw [this]
  rw [← Complex.exp_sum]
  congr 1
  simp only [Finset.sum_apply, Pi.smul_apply]
  simp only [zsmul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  ring

/-- **The half exponents lie in `K_n`**: for `t ∈ 𝓜ₙ` there is `h ∈ K_n` with `h = ω_t` and
`h² = σ(ᾱ^t)`. -/
theorem exists_half {t : ι → ℝ} (ht : t ∈ fracMult σ α ℓ) :
    ∃ h : B.halfField, (h : ℂ) = halfRoot ℓ t ∧
      h ^ 2 = rootFieldι σ B.ω (expPart σ α ℓ ht) := by
  obtain ⟨μ, hμ⟩ := B.hspan t ht
  refine ⟨∏ j, rootFieldω σ B.ω j ^ μ j, ?_, ?_⟩
  · have : ((∏ j, rootFieldω σ B.ω j ^ μ j : B.halfField) : ℂ) = ∏ j, B.ω j ^ μ j := by
      rw [show ((∏ j, rootFieldω σ B.ω j ^ μ j : B.halfField) : ℂ) =
        B.halfField.val (∏ j, rootFieldω σ B.ω j ^ μ j) from rfl, map_prod]
      refine prod_congr rfl fun j _ ↦ ?_
      rw [map_zpow₀]; rfl
    rw [this, hμ, B.halfRoot_sum]
  · apply Subtype.ext
    have hc : ((∏ j, rootFieldω σ B.ω j ^ μ j : B.halfField) : ℂ) = halfRoot ℓ t := by
      have : ((∏ j, rootFieldω σ B.ω j ^ μ j : B.halfField) : ℂ) = ∏ j, B.ω j ^ μ j := by
        rw [show ((∏ j, rootFieldω σ B.ω j ^ μ j : B.halfField) : ℂ) =
          B.halfField.val (∏ j, rootFieldω σ B.ω j ^ μ j) from rfl, map_prod]
        refine prod_congr rfl fun j _ ↦ ?_
        rw [map_zpow₀]; rfl
      rw [this, hμ, B.halfRoot_sum]
    change ((∏ j, rootFieldω σ B.ω j ^ μ j : B.halfField) : ℂ) ^ 2 = σ (expPart σ α ℓ ht)
    rw [hc, halfRoot_sq, expPart_exp ht]

omit [DecidableEq ι] in
/-- **Logarithms of the half exponents**: `ln w(h) = ½ Σ_i t_i ln w(α_i)` at every absolute value
`w` of `K_n`, for `h² = σ(ᾱ^t)`. -/
theorem log_half {t : ι → ℝ} (ht : t ∈ fracMult σ α ℓ) {h : B.halfField}
    (hsq : h ^ 2 = rootFieldι σ B.ω (expPart σ α ℓ ht)) (w : AbsoluteValue B.halfField ℝ) :
    Real.log (w h) = (1 / 2) * ∑ i, t i * Real.log (w (rootFieldι σ B.ω (α i))) := by
  set v : AbsoluteValue K ℝ := w.comp (rootFieldι σ B.ω).injective
  have hv : ∀ x : K, v x = w (rootFieldι σ B.ω x) := fun x ↦ rfl
  have h1 := expPart_log ht v
  rw [hv, ← hsq, map_pow, Real.log_pow] at h1
  simp only [hv] at h1
  push_cast at h1
  linarith

end HalfData

end Matveev
