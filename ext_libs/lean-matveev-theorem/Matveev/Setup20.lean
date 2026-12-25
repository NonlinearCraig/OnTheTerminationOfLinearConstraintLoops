module

public import Matveev.Eq6263
public import Matveev.Params
public import Matveev.Thm21Irreducible
public import Matveev.Cited.MatveevProp51

/-!
# The parameters of the irreducible case ([M] §§11–12, from §§5–6)

Blueprint M6c7b4. From the hypotheses of `matveev_irreducible_core`, the data
`P = (n, χ, D, N, B, Ω)` with `N = [𝓜ₙ : ℤⁿ]` and `Ω = A₁ ⋯ Aₙ` satisfy `MData.Valid`
(`exists_valid`): (5.1) is `matveev_prop51_index`, and (6.2)–(6.3) come from (6.1)
and (5.2) for the logarithms `j ≠ j₀` (`eq62_63`).
-/

@[expose] public section

open NumberField Height Real Finset

namespace Matveev

/-- **The parameters are valid** (see the module docstring). -/
theorem exists_valid {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j)
    (j₀ : ι) (B : ℝ) (hB1 : 1 ≤ B) (hn : 2 ≤ Fintype.card ι)
    (hL : 0.99 * (Cn (Fintype.card ι) (chi σ) * C0 (Fintype.card ι) (Module.finrank ℚ K) *
        W0 B (Module.finrank ℚ K) * (Module.finrank ℚ K : ℝ) ^ 2 * ∏ j, A j) ≤
        Fintype.card ι * (B * A j₀)) :
    ∃ P : MData, P.Valid ∧ P.n = Fintype.card ι ∧ P.κ = chi σ ∧
      P.D = Module.finrank ℚ K ∧ P.N = (intLattice ι).relIndex (fracMult σ α ℓ) ∧ P.B = B ∧
      P.Ω = ∏ j, A j := by
  obtain ⟨hN, h51⟩ := matveev_prop51_index σ α ℓ hℓ hind A hA
  set n := Fintype.card ι with hndef
  set D : ℝ := (Module.finrank ℚ K : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast Module.finrank_pos
  have hA0 : ∀ j, 0 < A j := fun j ↦
    lt_of_lt_of_le (norm_pos_iff.mpr (hind.ne_zero j)) (hA j).2
  have hχ := chi_eq_one_or_two σ
  -- (5.2) for `j ≠ j₀`
  set J' := (univ : Finset ι).erase j₀ with hJ'
  have hJ'card : J'.card = n - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ]
  have h52 := matveev_prop51 σ (ι := J') (fun j ↦ α j) (fun j ↦ ℓ j) (fun j ↦ hℓ j)
    (hind.comp (fun j : J' ↦ (j : ι)) Subtype.val_injective) (fun j ↦ A j) (fun j ↦ hA j)
  rw [Fintype.card_coe, hJ'card, prod_coe_sort J' A, ← hD] at h52
  have hprod : ∏ j, A j = A j₀ * ∏ j ∈ J', A j := (mul_prod_erase univ A (mem_univ j₀)).symm
  have hJ'eq : ∏ j ∈ J', A j = (∏ j, A j) / A j₀ := by
    rw [hprod, mul_div_cancel_left₀ _ (hA0 j₀).ne']
  have hc : (4 : ℝ) + ((n - 1 : ℕ) : ℝ) = (n : ℝ) + 3 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hJ'eq, hc] at h52
  obtain ⟨h62, h63⟩ := eq62_63 hn hχ hD1 hB1 (hA0 j₀) hL h52
  refine ⟨⟨n, chi σ, D, (intLattice ι).relIndex (fracMult σ α ℓ), B, ∏ j, A j⟩,
    ⟨hn, hχ, hD1, by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN, hB1,
      prod_pos fun j _ ↦ hA0 j, h51, h63, h62⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Matveev
