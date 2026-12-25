module

public import Matveev.Thm21
public import Matveev.ConstBounds

/-!
# Theorem 2.2 for independent logarithms, from Theorem 2.1 ([M], §21, case `r = n`)

Blueprint M6b2b. All `A_j ≥ max{D h(α_j), |ln α_j|, 0.16}` and `ln α_j` linearly independent:

* `b_{j₀} ≠ 0`: Theorem 2.1 (`matveev_thm21`) directly (`max{1, n/6} ≥ 1`);
* `b_{j₀} = 0`: Theorem 2.1 for the other `n − 1` terms, at an index `j₁` with `b_{j₁} ≠ 0` and
  with `B' = max{1, B A_{j₀}/A_{j₁}} ≤ 6.25 B A_{j₀}`; then
  `W₀(B') ≤ W₀(B) + ln(6.25 A_{j₀}) ≤ 6.25 A_{j₀} W₀(B)` (`W₀ ≥ 1`), `C₀(n−1) ≤ C₀(n)` and
  `6.25 C(n−1) ≤ 4e C(n−1) ≤ C(n)` (`four_e_Cn_le`). This replaces [M]'s use of (5.3) by
  `1/A_j ≤ 6.25`.
-/

@[expose] public section

open NumberField Height Real Finset

namespace Matveev

set_option maxHeartbeats 1000000 in
-- one assembly of explicit facts
/-- **Theorem 2.2 for independent logarithms** (all `A_j ≥ 0.16`), from Theorem 2.1. -/
theorem matveev_thm22_of_indep {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (hreal : chi σ = 1 → ∀ j, (ℓ j).im = 0)
    (b : ι → ℤ) (A : ι → ℝ)
    (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j ∧ 0.16 ≤ A j)
    (j₀ : ι) (B : ℝ) (hB1 : 1 ≤ B) (hBw : ∀ j, (|b j| : ℝ) * A j ≤ B * A j₀)
    (hΛ : ∑ j, (b j : ℂ) * ℓ j ≠ 0) :
    -(Cn (Fintype.card ι) (chi σ) * max 1 ((Fintype.card ι : ℝ) / 6) *
        C0 (Fintype.card ι) (Module.finrank ℚ K) * W0 B (Module.finrank ℚ K) *
        (Module.finrank ℚ K : ℝ) ^ 2 * ∏ j, A j)
      < log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  classical
  set D : ℝ := (Module.finrank ℚ K : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast Module.finrank_pos
  set m := Fintype.card ι with hm
  have hm1 : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨j₀⟩
  have hA16 : ∀ j, 0.16 ≤ A j := fun j ↦ (hA j).2.2
  have hA0 : ∀ j, 0 < A j := fun j ↦ (by norm_num : (0 : ℝ) < 0.16).trans_le (hA16 j)
  have hχ := chi_eq_one_or_two σ
  have hχ0 : 0 < chi σ := by rcases hχ with h | h <;> rw [h] <;> norm_num
  have hCn0 := Cn_nonneg m (chi σ)
  have hM1 : (1 : ℝ) ≤ max 1 ((m : ℝ) / 6) := le_max_left _ _
  have hC00 := C0_nonneg m hm1 hD1
  have hW1 := W0_ge_one hB1 hD1
  have hΩ0 : 0 ≤ ∏ j, A j := prod_nonneg fun j _ ↦ (hA0 j).le
  have hT0 : 0 ≤ D ^ 2 * ∏ j, A j := by positivity
  -- inserting the factor `max{1, n/6} ≥ 1`
  have hmax : Cn m (chi σ) * C0 m D * W0 B D * D ^ 2 * ∏ j, A j ≤
      Cn m (chi σ) * max 1 ((m : ℝ) / 6) * C0 m D * W0 B D * D ^ 2 * ∏ j, A j := by
    have h0 : 0 ≤ Cn m (chi σ) * C0 m D * W0 B D * (D ^ 2 * ∏ j, A j) := by positivity
    calc Cn m (chi σ) * C0 m D * W0 B D * D ^ 2 * ∏ j, A j
        = 1 * (Cn m (chi σ) * C0 m D * W0 B D * (D ^ 2 * ∏ j, A j)) := by ring
      _ ≤ max 1 ((m : ℝ) / 6) * (Cn m (chi σ) * C0 m D * W0 B D * (D ^ 2 * ∏ j, A j)) :=
          mul_le_mul_of_nonneg_right hM1 h0
      _ = _ := by ring
  rcases ne_or_eq (b j₀) 0 with hb | hb
  · -- `b_{j₀} ≠ 0`: Theorem 2.1
    have h21 := matveev_thm21 σ α ℓ hℓ hind hreal b A (fun j ↦ ⟨(hA j).1, (hA j).2.1⟩) j₀ hb B hB1
      hBw
    rw [← hD, ← hm] at h21
    linarith
  · -- `b_{j₀} = 0`: drop the term `j₀`
    obtain ⟨j₁, hj₁⟩ : ∃ j, b j ≠ 0 := by
      by_contra h
      push Not at h
      exact hΛ (by simp [h])
    have hj₁₀ : j₁ ≠ j₀ := fun h ↦ hj₁ (h ▸ hb)
    set ι' := {j // j ≠ j₀}
    have hind' : LinearIndependent ℤ (fun j : ι' ↦ ℓ j) := hind.comp _ Subtype.val_injective
    set B' := max 1 (B * A j₀ / A j₁) with hB'
    have hBw' : ∀ j : ι', (|b j| : ℝ) * A j ≤ B' * A (⟨j₁, hj₁₀⟩ : ι') := by
      intro j
      calc (|b j| : ℝ) * A j ≤ B * A j₀ := hBw j
        _ = B * A j₀ / A j₁ * A j₁ := by field_simp [(hA0 j₁).ne']
        _ ≤ B' * A j₁ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hA0 j₁).le
    have h21 := matveev_thm21 σ (ι := ι') (fun j ↦ α j) (fun j ↦ ℓ j) (fun j ↦ hℓ j) hind'
      (fun h j ↦ hreal h j) (fun j ↦ b j) (fun j ↦ A j) (fun j ↦ ⟨(hA j).1, (hA j).2.1⟩) ⟨j₁, hj₁₀⟩
      hj₁ B'
      (le_max_left _ _) hBw'
    rw [← hD] at h21
    -- the sums and products over `ι'`
    have hsum : ∑ j : ι', (b j : ℂ) * ℓ j = ∑ j, (b j : ℂ) * ℓ j := by
      rw [Fintype.sum_eq_add_sum_subtype_ne (fun j ↦ (b j : ℂ) * ℓ j) j₀, hb]
      simp only [Int.cast_zero, zero_mul, zero_add]
      exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl
    have hprod : ∏ j, A j = A j₀ * ∏ j : ι', A j := Fintype.prod_eq_mul_prod_subtype_ne A j₀
    have hcard : Fintype.card ι' + 1 = m := by
      have h1 := Fintype.card_subtype_compl (fun j : ι ↦ j = j₀)
      have h2 := Fintype.card_subtype_eq j₀
      have h3 : Fintype.card ι' = Fintype.card {j // ¬ j = j₀} := Fintype.card_congr (Equiv.refl _)
      omega
    rw [hsum] at h21
    set k := Fintype.card ι' with hk
    have hk1 : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨⟨j₁, hj₁₀⟩⟩
    set Ω' := ∏ j : ι', A j with hΩ'
    have hΩ'0 : 0 ≤ Ω' := prod_nonneg fun j _ ↦ (hA0 j).le
    -- `W₀(B') ≤ 6.25 A_{j₀} W₀(B)`
    have hB0 : 0 < B := by linarith
    have hcB : 1 ≤ 6.25 * A j₀ := by have := hA16 j₀; linarith
    have hB'le : B' ≤ 6.25 * A j₀ * B := by
      refine max_le ?_ ?_
      · nlinarith
      · rw [div_le_iff₀ (hA0 j₁)]
        have := hA16 j₁
        have : 0 ≤ B * A j₀ := mul_nonneg hB0.le (hA0 j₀).le
        nlinarith
    have hW' : W0 B' D ≤ 6.25 * A j₀ * W0 B D := by
      have h1 := W0_mono (by positivity : (0 : ℝ) < 1) (le_max_left 1 (B * A j₀ / A j₁)) hD1
      rw [← hB'] at h1
      have h2 : W0 B' D ≤ W0 (6.25 * A j₀ * B) D :=
        W0_mono (lt_of_lt_of_le one_pos (le_max_left _ _)) hB'le hD1
      rw [W0_mul_left (by positivity) hB0 hD1] at h2
      have h3 : log (6.25 * A j₀) ≤ 6.25 * A j₀ - 1 :=
        log_le_sub_one_of_pos (by positivity)
      nlinarith
    -- the constants
    have hCk := four_e_Cn_le k (chi σ) hχ0
    rw [show k + 1 = m from hcard] at hCk
    have he := exp_one_gt_d9
    have hCk0 := Cn_nonneg k (chi σ)
    have hC6 : 6.25 * Cn k (chi σ) ≤ Cn m (chi σ) := by nlinarith
    have hC0k := C0_le_succ k hk1 hD1
    rw [show k + 1 = m from hcard] at hC0k
    have hC0k0 := C0_nonneg k hk1 hD1
    have hW'0 := W0_nonneg (le_max_left 1 (B * A j₀ / A j₁)) hD1
    rw [← hB'] at hW'0
    have hcmp : Cn k (chi σ) * C0 k D * W0 B' D * D ^ 2 * Ω' ≤
        Cn m (chi σ) * C0 m D * W0 B D * D ^ 2 * ∏ j, A j := by
      rw [hprod]
      have hD2 : 0 ≤ D ^ 2 * Ω' := by positivity
      calc Cn k (chi σ) * C0 k D * W0 B' D * D ^ 2 * Ω'
          = Cn k (chi σ) * C0 k D * W0 B' D * (D ^ 2 * Ω') := by ring
        _ ≤ Cn k (chi σ) * C0 m D * (6.25 * A j₀ * W0 B D) * (D ^ 2 * Ω') := by
            have hx : 0 ≤ Cn k (chi σ) * C0 m D := mul_nonneg hCk0 hC00
            exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hC0k hCk0)
              hW' hW'0 hx) hD2
        _ = (6.25 * Cn k (chi σ)) * C0 m D * W0 B D * D ^ 2 * (A j₀ * Ω') := by ring
        _ ≤ Cn m (chi σ) * C0 m D * W0 B D * D ^ 2 * (A j₀ * Ω') := by
            have : 0 ≤ C0 m D * W0 B D * D ^ 2 * (A j₀ * Ω') := by
              have := (hA0 j₀).le; positivity
            nlinarith
    linarith

end Matveev
