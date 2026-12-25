module

public import Mathlib.Algebra.BigOperators.Fin
public import Matveev.Sized

/-!
# Baker's Chapter 3: normalization and elimination

Blueprint C11d. The algebraic steps that connect the main step (`main_step`, C11c) to the
induction on the number of logarithms (C11e). For `Λ = σβ₀ + Σ_{i ≤ n} σβ_i ℓ_i` with
coefficients sized by `(δ, B)` (`Sized`, `D = [K : ℚ]`):

* `Sized.one_le_norm_mul_pow`: a nonzero sized `x` has `1 ≤ |σ x| G^D` (Liouville);
* `normalize`: if `β_j ≠ 0`, then `Λ = σ(−β_j) · Λ'` with
  `Λ' = σβ'₀ + Σ_k σβ'_k ℓ_{s(k)} − ℓ_j` (`s = j.succAbove`), the normalized form of
  `main_step`, with `β'` sized by `(δ', B^{D+1})`;
* `relation_insertNth`: a relation `Σ_k b_k ℓ_{s(k)} + bₙ ℓ_j = 0` (as `main_step` gives it)
  is a relation `Σ_i c_i ℓ_i = 0` on the whole family;
* `eliminate`: from such a relation with `c_j ≠ 0`, `c_j Λ` is a linear form in the `n`
  logarithms `ℓ_{s(k)}`, with coefficients `c_j β_{s(k)} − c_{s(k)} β_j` sized by
  `(δ, 2 max(1, L₀) B)`.
-/

@[expose] public section

open Finset Module NumberField

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

namespace Sized

/-- **Liouville for sized numbers**: `1 ≤ |σ x| · G^D` for `x ≠ 0` sized by `(δ, G)`. -/
theorem one_le_norm_mul_pow {δ : ℕ} {G : ℝ} {x : K} (h : Sized δ G x) (hx : x ≠ 0)
    (σ : K →+* ℂ) : 1 ≤ ‖σ x‖ * G ^ finrank ℚ K := by
  have hδ : (δ : K) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne'
  have hD : 1 ≤ finrank ℚ K := finrank_pos
  have h1 := one_le_norm_mul_house_pow σ h.2.2.1 (mul_ne_zero hδ hx)
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h1
  have hG := h.one_le
  have h2 : house ((δ : K) * x) ^ (finrank ℚ K - 1) ≤ G ^ (finrank ℚ K - 1) :=
    pow_le_pow_left₀ (house_nonneg _) h.2.2.2 _
  calc (1 : ℝ) ≤ δ * ‖σ x‖ * house ((δ : K) * x) ^ (finrank ℚ K - 1) := h1
    _ ≤ G * ‖σ x‖ * G ^ (finrank ℚ K - 1) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right h.2.1 (norm_nonneg _)) h2
          (pow_nonneg (house_nonneg _) _) (by positivity)
    _ = ‖σ x‖ * G ^ finrank ℚ K := by
        rw [show finrank ℚ K = finrank ℚ K - 1 + 1 by omega, pow_succ]
        simp only [Nat.add_sub_cancel]
        ring

end Sized

namespace Baker

/-- **Normalization.** If `β_j ≠ 0`, then `Λ = σ(−β_j) · (σβ'₀ + Σ_k σβ'_k ℓ_{s(k)} − ℓ_j)` with
`β' = β/(−β_j)` sized by `(δ', B^{D+1})`. -/
theorem normalize {n : ℕ} (σ : K →+* ℂ) (ℓ : Fin (n + 1) → ℂ) (j : Fin (n + 1)) {δ : ℕ} {B : ℝ}
    {β₀ : K} {β : Fin (n + 1) → K} (sβ₀ : Sized δ B β₀) (sβ : ∀ i, Sized δ B (β i))
    (hj : β j ≠ 0) :
    ∃ (δ' : ℕ) (β₀' : K) (β' : Fin n → K), Sized δ' (B ^ (finrank ℚ K + 1)) β₀' ∧
      (∀ k, Sized δ' (B ^ (finrank ℚ K + 1)) (β' k)) ∧
      σ β₀ + ∑ i, σ (β i) * ℓ i =
        σ (-β j) * ((σ β₀' + ∑ k, σ (β' k) * ℓ (j.succAbove k)) - ℓ j) := by
  have hnj : -β j ≠ 0 := neg_ne_zero.mpr hj
  obtain ⟨δi, hinv⟩ := (sβ j).neg.inv hnj
  have hpow : B ^ (finrank ℚ K + 1) = B * B ^ finrank ℚ K := pow_succ' _ _
  refine ⟨δ * δi, β₀ * (-β j)⁻¹, fun k ↦ β (j.succAbove k) * (-β j)⁻¹, ?_, fun k ↦ ?_, ?_⟩
  · rw [hpow]; exact sβ₀.mul hinv
  · rw [hpow]; exact (sβ _).mul hinv
  · have hu : σ (-β j) ≠ 0 := (map_ne_zero σ).mpr hnj
    have e : ∀ x : K, σ (-β j) * σ (x * (-β j)⁻¹) = σ x := fun x ↦ by
      rw [map_mul, map_inv₀]; field_simp
    rw [Fin.sum_univ_succAbove _ j, mul_sub, mul_add, e, mul_sum]
    have e2 : ∑ k, σ (-β j) * (σ (β (j.succAbove k) * (-β j)⁻¹) * ℓ (j.succAbove k)) =
        ∑ k, σ (β (j.succAbove k)) * ℓ (j.succAbove k) :=
      sum_congr rfl fun k _ ↦ by rw [← mul_assoc, e]
    rw [e2, map_neg]
    ring

/-- A relation in the split form of `main_step` is a relation on the whole family. -/
lemma relation_insertNth {n : ℕ} (ℓ : Fin (n + 1) → ℂ) (j : Fin (n + 1)) {L₀ : ℕ}
    (b : Fin n → ℤ) (bn : ℤ) (hne : (∃ r, b r ≠ 0) ∨ bn ≠ 0) (hb : ∀ r, |b r| ≤ L₀)
    (hbn : |bn| ≤ L₀) (hrel : ∑ r, (b r : ℂ) * ℓ (j.succAbove r) + (bn : ℂ) * ℓ j = 0) :
    ∃ c : Fin (n + 1) → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, |c i| ≤ L₀) ∧ ∑ i, (c i : ℂ) * ℓ i = 0 := by
  refine ⟨Fin.insertNth j bn b, ?_, fun i ↦ ?_, ?_⟩
  · rcases hne with ⟨r, hr⟩ | h
    · exact ⟨j.succAbove r, by rwa [Fin.insertNth_apply_succAbove]⟩
    · exact ⟨j, by rwa [Fin.insertNth_apply_same]⟩
  · rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · rwa [Fin.insertNth_apply_same]
    · rw [Fin.insertNth_apply_succAbove]; exact hb k
  · rw [Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same]
    simp only [Fin.insertNth_apply_succAbove]
    rw [← hrel]; ring

/-- **Elimination.** From a relation `Σ_i c_i ℓ_i = 0` with `c_j ≠ 0`, `|c| ≤ L₀`, the form
`c_j Λ` is a linear form in the `n` logarithms `ℓ_{s(k)}` with coefficients sized by
`(δ, 2 max(1, L₀) B)`. -/
theorem eliminate {n : ℕ} (σ : K →+* ℂ) {ℓ : Fin (n + 1) → ℂ} {c : Fin (n + 1) → ℤ}
    {L₀ : ℕ} (hc : ∀ i, |c i| ≤ L₀) (hrel : ∑ i, (c i : ℂ) * ℓ i = 0) (j : Fin (n + 1))
    {δ : ℕ} {B : ℝ} {β₀ : K} {β : Fin (n + 1) → K} (sβ₀ : Sized δ B β₀)
    (sβ : ∀ i, Sized δ B (β i)) :
    ∃ (β₀' : K) (β' : Fin n → K), Sized δ (2 * max 1 (L₀ : ℝ) * B) β₀' ∧
      (∀ k, Sized δ (2 * max 1 (L₀ : ℝ) * B) (β' k)) ∧
      σ β₀' + ∑ k, σ (β' k) * ℓ (j.succAbove k) = (c j : ℂ) * (σ β₀ + ∑ i, σ (β i) * ℓ i) := by
  have hB := sβ₀.one_le
  have hcm : ∀ i, max 1 |((c i : ℤ) : ℝ)| ≤ max 1 (L₀ : ℝ) := fun i ↦
    max_le_max le_rfl (by exact_mod_cast hc i)
  have hm1 : (1 : ℝ) ≤ max 1 (L₀ : ℝ) := le_max_left _ _
  -- `c_i x` is sized by `(δ, max(1, L₀) B)`
  have sm : ∀ (i : Fin (n + 1)) {x : K}, Sized δ B x →
      Sized δ (max 1 (L₀ : ℝ) * B) ((c i : K) * x) := fun i x hx ↦
    (hx.intCast_mul (c i)).mono (mul_le_mul_of_nonneg_right (hcm i) (by linarith))
  have hle : max 1 (L₀ : ℝ) * B ≤ 2 * max 1 (L₀ : ℝ) * B := by nlinarith
  refine ⟨(c j : K) * β₀,
    fun k ↦ (c j : K) * β (j.succAbove k) - (c (j.succAbove k) : K) * β j,
    (sm j sβ₀).mono hle, fun k ↦ ?_, ?_⟩
  · have := (sm j (sβ (j.succAbove k))).add_same (sm (j.succAbove k) (sβ j)).neg
    rw [← sub_eq_add_neg] at this
    exact this.mono (le_of_eq (by ring))
  · have e : ∑ k, σ ((c j : K) * β (j.succAbove k) - (c (j.succAbove k) : K) * β j) *
          ℓ (j.succAbove k) =
        (c j : ℂ) * ∑ k, σ (β (j.succAbove k)) * ℓ (j.succAbove k) -
          σ (β j) * ∑ k, (c (j.succAbove k) : ℂ) * ℓ (j.succAbove k) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      simp only [map_sub, map_mul, map_intCast]
      ring
    rw [e, Fin.sum_univ_succAbove _ j]
    rw [Fin.sum_univ_succAbove _ j] at hrel
    simp only [map_mul, map_intCast]
    linear_combination (-(σ (β j))) * hrel

end Baker

end Matveev
