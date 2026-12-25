module

public import Matveev.MatveevConstants
public import Mathlib.GroupTheory.Index
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The lattice of fractional multipowers ([M] §10)

Blueprint M6c2b. Let `α_j ∈ K` with logarithms `ℓ_j` (`exp ℓ_j = σ α_j`). [M] considers the
vectors `a_j` in the extended logarithmic space `𝓔_κ`, the lattice
`Mₙ = ⟨a₁, …, aₙ⟩_ℝ ∩ M_κ(K)` and the corresponding lattice `𝓜ₙ ⊆ ℝⁿ` of *multipowers*. A
multipower `l ∈ ℝⁿ` lies in `𝓜ₙ` iff `Σ l_j a_j` is the extended logarithmic image of some
`γ ∈ K*`. That is:
* `ln|γ|_v = Σ l_j ln|α_j|_v` at every place `v`;
* `Σ l_j ln α_j` is a logarithm of `σ(γ)`. For `κ = 2` the coordinate of the conjugate
  embedding is the complex conjugate, so it needs no separate condition.

We quantify over **all** absolute values `v : K → ℝ` (`fracMult`). By Ostrowski every
absolute value is trivial or a positive power of a place, so this is the same condition, and it
avoids Mathlib's place API.

`ℤⁿ ⊆ 𝓜ₙ` (`intLattice_le_fracMult`), and [M]'s `N = [𝓜ₙ : ℤⁿ]` is
`(intLattice ι).relIndex (fracMult σ α ℓ)`. That it is finite is proved in
`Matveev/FracLattice.lean`.
-/

@[expose] public section

open Real Finset

namespace Matveev

/-- The integer lattice `ℤ^ι ⊆ ℝ^ι`. -/
def intLattice (ι : Type*) : AddSubgroup (ι → ℝ) where
  carrier := {l | ∀ j, ∃ k : ℤ, l j = k}
  zero_mem' := fun j ↦ ⟨0, by simp⟩
  add_mem' := by
    intro a b ha hb j
    obtain ⟨k₁, h₁⟩ := ha j
    obtain ⟨k₂, h₂⟩ := hb j
    exact ⟨k₁ + k₂, by simp [h₁, h₂]⟩
  neg_mem' := by
    intro a ha j
    obtain ⟨k, h⟩ := ha j
    exact ⟨-k, by simp [h]⟩

variable {K : Type*} [Field K]

/-- [M] §10: the lattice `𝓜ₙ` of fractional multipowers `l` such that `α^l ∈ K` (see the module
docstring). -/
def fracMult (σ : K →+* ℂ) {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ) :
    AddSubgroup (ι → ℝ) where
  carrier := {l | ∃ γ : K, γ ≠ 0 ∧ Complex.exp (∑ j, (l j : ℂ) * ℓ j) = σ γ ∧
    ∀ v : AbsoluteValue K ℝ, Real.log (v γ) = ∑ j, l j * Real.log (v (α j))}
  zero_mem' := ⟨1, one_ne_zero, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨γ, hγ, he, hv⟩ ⟨γ', hγ', he', hv'⟩
    refine ⟨γ * γ', mul_ne_zero hγ hγ', ?_, fun v ↦ ?_⟩
    · simp only [Pi.add_apply, Complex.ofReal_add, add_mul, sum_add_distrib, Complex.exp_add,
        he, he', map_mul]
    · rw [map_mul, Real.log_mul (by simpa using hγ) (by simpa using hγ'), hv, hv']
      simp only [Pi.add_apply, add_mul, sum_add_distrib]
  neg_mem' := by
    rintro a ⟨γ, hγ, he, hv⟩
    refine ⟨γ⁻¹, inv_ne_zero hγ, ?_, fun v ↦ ?_⟩
    · simp only [Pi.neg_apply, Complex.ofReal_neg, neg_mul, sum_neg_distrib, Complex.exp_neg,
        he, map_inv₀]
    · rw [map_inv₀, Real.log_inv, hv]
      simp only [Pi.neg_apply, neg_mul, sum_neg_distrib]

/-- `ℤ^ι ⊆ 𝓜ₙ`: integer multipowers are numbers `∏ α_j^{k_j} ∈ K`. -/
theorem intLattice_le_fracMult (σ : K →+* ℂ) {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) : intLattice ι ≤ fracMult σ α ℓ := by
  intro l hl
  choose k hk using hl
  have hα0 : ∀ j, α j ≠ 0 := fun j h ↦ by
    have := hℓ j; rw [h, map_zero] at this; exact Complex.exp_ne_zero _ this
  refine ⟨∏ j, α j ^ k j, prod_ne_zero_iff.mpr fun j _ ↦ zpow_ne_zero _ (hα0 j), ?_, fun v ↦ ?_⟩
  · rw [Complex.exp_sum, map_prod]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [hk j, Complex.ofReal_intCast, Complex.exp_intCast_mul, hℓ j, map_zpow₀]
  · rw [map_prod, Real.log_prod (fun j _ ↦ by
      rw [map_zpow₀]; exact zpow_ne_zero _ ((AbsoluteValue.ne_zero_iff v).mpr (hα0 j)))]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [map_zpow₀, Real.log_zpow, hk j]

end Matveev
