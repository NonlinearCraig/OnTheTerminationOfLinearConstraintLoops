module

public import Matveev.Coeffs9
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# A `ℤ`-basis of the lattice `𝓜ₙ`

Blueprint M6c5d1. If `[Λ : ℤⁿ] = N ≠ 0`, then `N·Λ ⊆ ℤⁿ`, so `Λ` lies in the `ℤ`-span of the
vectors `N⁻¹eᵢ`. A submodule of a free `ℤ`-module of rank `n` is free of rank `n' ≤ n`
(`Submodule.basisOfPidOfLESpan`). So `Λ` has a `ℤ`-basis `e₁, …, e_{n'}`, `n' ≤ n`
(`exists_lat_basis`).
-/

@[expose] public section

open Finset

namespace Matveev

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A `ℤ`-basis of `Λ`**: `e₁, …, e_{n'} ∈ Λ`, `n' ≤ n`, with every `l ∈ Λ` an integer
combination. -/
theorem exists_lat_basis (Λ : AddSubgroup (ι → ℝ))
    (hN : (intLattice ι).relIndex Λ ≠ 0) :
    ∃ (n' : ℕ) (e : Fin n' → ι → ℝ), n' ≤ Fintype.card ι ∧ (∀ j, e j ∈ Λ) ∧
      ∀ l ∈ Λ, ∃ μ : Fin n' → ℤ, l = ∑ j, μ j • e j := by
  classical
  set N := (intLattice ι).relIndex Λ with hNdef
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  set b : ι → (ι → ℝ) := fun i ↦ (N : ℝ)⁻¹ • Pi.single i (1 : ℝ) with hb
  -- `b` is `ℤ`-linearly independent
  have hbR : LinearIndependent ℝ b := by
    have h := (Pi.basisFun ℝ ι).linearIndependent
    have : b = fun i ↦ (N : ℝ)⁻¹ • (Pi.basisFun ℝ ι) i := by
      funext i; simp [hb, Pi.basisFun_apply]
    rw [this]
    exact h.units_smul (fun _ ↦ Units.mk0 _ (inv_ne_zero hN0))
  have hbZ : LinearIndependent ℤ b :=
    hbR.restrict_scalars' ℤ
  -- `Λ ⊆ span_ℤ b`
  set Λs := Λ.toIntSubmodule with hΛs
  have hle : Λs ≤ Submodule.span ℤ (Set.range b) := by
    intro l hl
    have hl' : l ∈ Λ := hl
    have hNl := nsmul_mem_intLattice hl'
    have hk : ∀ i, ∃ k : ℤ, (N • l) i = k := hNl
    choose k hk using hk
    have e : l = ∑ i, k i • b i := by
      funext j
      rw [Finset.sum_apply]
      have hj := hk j
      simp only [Pi.smul_apply, nsmul_eq_mul] at hj
      have hterm : ∀ i, (k i • b i) j = if i = j then (k i : ℝ) * (N : ℝ)⁻¹ else 0 := by
        intro i
        simp only [hb, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, Pi.single_apply]
        by_cases h : j = i
        · subst h; simp
        · simp [h, Ne.symm h]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← hj]
      field_simp
    rw [e]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨n', B⟩ := Submodule.basisOfPidOfLESpan hbZ hle
  have hcard : n' ≤ Fintype.card ι := by
    have := Module.Basis.card_le_card_of_le hle (Module.Basis.span hbZ) B
    simpa using this
  refine ⟨n', fun j ↦ (B j : ι → ℝ), hcard, fun j ↦ (B j).2, fun l hl ↦ ?_⟩
  refine ⟨B.repr ⟨l, hl⟩, ?_⟩
  have h := B.sum_repr ⟨l, hl⟩
  have h' := congrArg (fun x : Λs ↦ (x : ι → ℝ)) h
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
  exact h'.symm

end Matveev
