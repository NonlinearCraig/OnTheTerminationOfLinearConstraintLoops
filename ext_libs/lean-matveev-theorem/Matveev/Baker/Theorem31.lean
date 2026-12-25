module

public import Matveev.Baker.MainStep
public import Matveev.Baker.Elimination

/-!
# Baker's Theorem 3.1 (effective lower bound for linear forms in logarithms)

Blueprint C11e. Let `K` be a number field, `σ : K →+* ℂ`, `α_i ∈ K` and `ℓ_i` logarithms
(`e^{ℓ_i} = σ α_i`). There is `C > 0` such that for all `B ≥ 2` and all `β₀, β_i ∈ K` with a
common denominator `δ ≤ B` (`δ β` algebraic integers) and houses `house (δ β) ≤ B`,

`Λ = σβ₀ + Σ_i σβ_i ℓ_i` is either `0` or `|Λ| > B^{−C}` (`baker_effective`).

The proof (`baker_core`, in the form `Λ = 0 ∨ 1 ≤ |Λ| B^C` with `C ∈ ℕ`) is by induction on
the number `n` of logarithms, for all families at once:

* `n = 0`: Liouville (`Sized.one_le_norm_mul_pow`).
* Some `ℓ_{i₀} = 0`: `Λ` is a form in the other `n` logarithms.
* All `ℓ_i ≠ 0`, all `β_i = 0`: Liouville for `β₀`.
* Otherwise `β_j ≠ 0` for some `j`, and `Λ = σ(−β_j) Λ'` (`normalize`, `B' = B^{D+1}`).
  If `|Λ'| > B'^{−C₁}` (`C₁` from `main_step` for the split at `j`), Liouville for `β_j`
  concludes. Otherwise `main_step` gives an integer relation, and `c_{i₁} Λ` is a form in the
  other `n` logarithms with coefficients sized by `2 max(1, L) B` (`eliminate`); the induction
  hypothesis for that subfamily concludes, the constant factors being absorbed by `B^m`.
The constants are maxima over the `n + 1` choices of `j` and `i₁` (`Finset.sup`).
-/

@[expose] public section

open Real Finset Module NumberField

namespace Matveev.Baker

variable {K : Type*} [Field K] [NumberField K]

/-- `B^{−c} < X` gives `1 ≤ X B^{⌈c⌉}` for `B ≥ 1`. -/
lemma one_le_mul_pow_of_rpow_lt {X B c : ℝ} (hB : 1 ≤ B) (h : B ^ (-c) < X) :
    1 ≤ X * B ^ ⌈c⌉₊ := by
  have hpos : 0 < B ^ ⌈c⌉₊ := pow_pos (by linarith) _
  have h1 : B ^ (-(⌈c⌉₊ : ℝ)) ≤ B ^ (-c) :=
    Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg (Nat.le_ceil c))
  rw [Real.rpow_neg (by linarith), Real.rpow_natCast] at h1
  have := mul_lt_mul_of_pos_right (h1.trans_lt h) hpos
  rw [inv_mul_cancel₀ hpos.ne'] at this
  exact this.le

/-- A single sized number: `σ β₀ = 0` or `1 ≤ |σ β₀| B^D`. -/
lemma const_case (σ : K →+* ℂ) {δ : ℕ} {B : ℝ} {β₀ : K} (s : Sized δ B β₀) :
    σ β₀ = 0 ∨ 1 ≤ ‖σ β₀‖ * B ^ finrank ℚ K := by
  by_cases h : β₀ = 0
  · left; simp [h]
  · right; exact s.one_le_norm_mul_pow h σ

set_option maxHeartbeats 1000000 in
-- the induction step assembles many explicit facts
/-- **Theorem 3.1, multiplicative form**: `Λ = 0 ∨ 1 ≤ |Λ| B^C` with `C ∈ ℕ`. -/
theorem baker_core (σ : K →+* ℂ) : ∀ (n : ℕ) (α : Fin n → K) (ℓ : Fin n → ℂ),
    (∀ i, Complex.exp (ℓ i) = σ (α i)) →
    ∃ C : ℕ, ∀ B : ℝ, 2 ≤ B → ∀ (δ : ℕ) (β₀ : K) (β : Fin n → K),
      Sized δ B β₀ → (∀ i, Sized δ B (β i)) →
      σ β₀ + ∑ i, σ (β i) * ℓ i = 0 ∨ 1 ≤ ‖σ β₀ + ∑ i, σ (β i) * ℓ i‖ * B ^ C := by
  classical
  intro n
  induction n with
  | zero =>
    intro α ℓ hℓ
    refine ⟨finrank ℚ K, fun B hB δ β₀ β sβ₀ sβ ↦ ?_⟩
    simp only [Fin.sum_univ_zero, add_zero]
    exact const_case σ sβ₀
  | succ n ih =>
    intro α ℓ hℓ
    by_cases hz : ∃ i₀, ℓ i₀ = 0
    · -- a vanishing logarithm: drop it
      obtain ⟨i₀, hi₀⟩ := hz
      obtain ⟨C, hC⟩ := ih (α ∘ i₀.succAbove) (ℓ ∘ i₀.succAbove) (fun k ↦ hℓ _)
      refine ⟨C, fun B hB δ β₀ β sβ₀ sβ ↦ ?_⟩
      have e : σ β₀ + ∑ i, σ (β i) * ℓ i =
          σ β₀ + ∑ k, σ ((β ∘ i₀.succAbove) k) * (ℓ ∘ i₀.succAbove) k := by
        rw [Fin.sum_univ_succAbove _ i₀, hi₀, mul_zero, zero_add]; rfl
      rw [e]
      exact hC B hB δ β₀ _ sβ₀ fun k ↦ sβ _
    push Not at hz
    -- the induction hypothesis for each subfamily, and the main step for each split
    choose C' hC' using fun j : Fin (n + 1) ↦
      ih (α ∘ j.succAbove) (ℓ ∘ j.succAbove) (fun k ↦ hℓ _)
    choose C₁ hC₁0 L₀ hms using fun j : Fin (n + 1) ↦
      main_step (N := n) σ (α := α ∘ j.succAbove) (αn := α j) (ℓ := ℓ ∘ j.succAbove)
        (ℓn := ℓ j) (fun r ↦ hℓ _) (hℓ j) (fun r ↦ hz _)
    obtain ⟨L, hL⟩ : ∃ L : ℕ, L = univ.sup L₀ := ⟨_, rfl⟩
    obtain ⟨Cm, hCm⟩ : ∃ Cm : ℕ, Cm = univ.sup fun j ↦ ⌈C₁ j⌉₊ := ⟨_, rfl⟩
    obtain ⟨Cs, hCs⟩ : ∃ Cs : ℕ, Cs = univ.sup C' := ⟨_, rfl⟩
    have hL1 : (1 : ℝ) ≤ max 1 (L : ℝ) := le_max_left _ _
    have h2L1 : (1 : ℝ) ≤ 2 * max 1 (L : ℝ) := by linarith
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max 1 (L : ℝ) * (2 * max 1 (L : ℝ)) ^ Cs)
      (by norm_num : (1 : ℝ) < 2)
    refine ⟨finrank ℚ K + (finrank ℚ K + 1) * Cm + (m + Cs), fun B hB δ β₀ β sβ₀ sβ ↦ ?_⟩
    have hB1 : (1 : ℝ) ≤ B := by linarith
    have hB0 : (0 : ℝ) ≤ B := by linarith
    -- it suffices to reach some exponent `e ≤ C`
    have key : ∀ e : ℕ, e ≤ finrank ℚ K + (finrank ℚ K + 1) * Cm + (m + Cs) →
        1 ≤ ‖σ β₀ + ∑ i, σ (β i) * ℓ i‖ * B ^ e →
        1 ≤ ‖σ β₀ + ∑ i, σ (β i) * ℓ i‖ * B ^ (finrank ℚ K + (finrank ℚ K + 1) * Cm + (m + Cs)) :=
      fun e he h ↦ h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 he) (norm_nonneg _))
    by_cases hβ : ∀ i, β i = 0
    · -- `Λ = σ β₀`
      have e : σ β₀ + ∑ i, σ (β i) * ℓ i = σ β₀ := by simp [hβ]
      rcases const_case σ sβ₀ with h | h
      · left; rw [e]; exact h
      · right; rw [← e] at h; exact key _ (by omega) h
    push Not at hβ
    obtain ⟨j, hj⟩ := hβ
    obtain ⟨δ', β₀', β', s₀, s', hnorm⟩ := normalize σ ℓ j sβ₀ sβ hj
    have hB' : 2 ≤ B ^ (finrank ℚ K + 1) := hB.trans (le_self_pow₀ hB1 (by omega))
    by_cases hsmall : ‖(σ β₀' + ∑ k, σ (β' k) * ℓ (j.succAbove k)) - ℓ j‖ ≤
        (B ^ (finrank ℚ K + 1)) ^ (-C₁ j)
    · -- an integer relation: eliminate a logarithm
      obtain ⟨b, bn, hne, hb, hbn, hrel⟩ :=
        hms j (B ^ (finrank ℚ K + 1)) hB' δ' β₀' β' s₀ s' hsmall
      obtain ⟨c, ⟨i₁, hi₁⟩, hcL, hcrel⟩ := relation_insertNth ℓ j b bn hne hb hbn hrel
      have hLj : L₀ j ≤ L := hL ▸ Finset.le_sup (f := L₀) (mem_univ j)
      have hcL' : ∀ i, |c i| ≤ (L : ℤ) := fun i ↦ (hcL i).trans (by exact_mod_cast hLj)
      obtain ⟨β₀'', β'', s₀'', s'', hE⟩ := eliminate σ hcL' hcrel i₁ sβ₀ sβ
      have hB'' : 2 ≤ 2 * max 1 (L : ℝ) * B := by nlinarith
      have hE' : σ β₀'' + ∑ k, σ (β'' k) * (ℓ ∘ i₁.succAbove) k =
          (c i₁ : ℂ) * (σ β₀ + ∑ i, σ (β i) * ℓ i) := hE
      rcases hC' i₁ (2 * max 1 (L : ℝ) * B) hB'' δ β₀'' β'' s₀'' s'' with h0 | h1
      · left
        rw [hE'] at h0
        exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast hi₁)
      · right
        rw [hE', norm_mul] at h1
        set X := ‖σ β₀ + ∑ i, σ (β i) * ℓ i‖ with hX
        have hX0 : 0 ≤ X := norm_nonneg _
        have hcn : ‖(c i₁ : ℂ)‖ ≤ max 1 (L : ℝ) := by
          rw [Complex.norm_intCast]
          exact (by exact_mod_cast hcL' i₁ : |((c i₁ : ℤ) : ℝ)| ≤ L).trans (le_max_right _ _)
        have hCi : C' i₁ ≤ Cs := hCs ▸ Finset.le_sup (f := C') (mem_univ i₁)
        have hP0 : (0 : ℝ) ≤ (2 * max 1 (L : ℝ)) ^ Cs := pow_nonneg (by linarith) _
        have hBC0 : (0 : ℝ) ≤ B ^ Cs := pow_nonneg hB0 _
        have h2m : (2 : ℝ) ^ m ≤ B ^ m := pow_le_pow_left₀ (by norm_num) hB m
        refine key (m + Cs) (by omega) ?_
        calc (1 : ℝ) ≤ ‖(c i₁ : ℂ)‖ * X * (2 * max 1 (L : ℝ) * B) ^ C' i₁ := h1
          _ ≤ max 1 (L : ℝ) * X * ((2 * max 1 (L : ℝ)) ^ Cs * B ^ Cs) := by
              rw [mul_pow]
              exact mul_le_mul (mul_le_mul_of_nonneg_right hcn hX0)
                (mul_le_mul (pow_le_pow_right₀ h2L1 hCi) (pow_le_pow_right₀ hB1 hCi)
                  (pow_nonneg hB0 _) hP0)
                (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hB0 _))
                (mul_nonneg (by linarith) hX0)
          _ = X * (max 1 (L : ℝ) * (2 * max 1 (L : ℝ)) ^ Cs) * B ^ Cs := by ring
          _ ≤ X * 2 ^ m * B ^ Cs :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm.le hX0) hBC0
          _ ≤ X * B ^ m * B ^ Cs :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2m hX0) hBC0
          _ = X * B ^ (m + Cs) := by rw [pow_add]; ring
    · -- `|Λ'|` is not small: Liouville for `β_j`
      right
      push Not at hsmall
      have h2 := one_le_mul_pow_of_rpow_lt (by linarith) hsmall
      have h1 := (sβ j).one_le_norm_mul_pow hj σ
      have hCj : ⌈C₁ j⌉₊ ≤ Cm := hCm ▸ Finset.le_sup (f := fun j ↦ ⌈C₁ j⌉₊) (mem_univ j)
      refine key (finrank ℚ K + (finrank ℚ K + 1) * ⌈C₁ j⌉₊) (by nlinarith) ?_
      calc (1 : ℝ) ≤ (‖σ (β j)‖ * B ^ finrank ℚ K) *
            (‖(σ β₀' + ∑ k, σ (β' k) * ℓ (j.succAbove k)) - ℓ j‖ *
              (B ^ (finrank ℚ K + 1)) ^ ⌈C₁ j⌉₊) := one_le_mul_of_one_le_of_one_le h1 h2
        _ = _ := by
            rw [hnorm, norm_mul, map_neg, norm_neg, ← pow_mul, pow_add]
            ring

/-- **Baker's Theorem 3.1** (effective form, with coefficients measured by a common
denominator `δ ≤ B` and houses `≤ B`). -/
theorem baker_effective (σ : K →+* ℂ) {n : ℕ} (α : Fin n → K) (ℓ : Fin n → ℂ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = σ (α i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B → ∀ (δ : ℕ) (β₀ : K) (β : Fin n → K),
      0 < δ → (δ : ℝ) ≤ B → IsIntegral ℤ ((δ : K) * β₀) → house ((δ : K) * β₀) ≤ B →
      (∀ i, IsIntegral ℤ ((δ : K) * β i) ∧ house ((δ : K) * β i) ≤ B) →
      σ β₀ + ∑ i, σ (β i) * ℓ i = 0 ∨ B ^ (-C) < ‖σ β₀ + ∑ i, σ (β i) * ℓ i‖ := by
  obtain ⟨C, hC⟩ := baker_core σ n α ℓ hℓ
  refine ⟨C + 1, by positivity, fun B hB δ β₀ β h0 h1 h2 h3 h4 ↦ ?_⟩
  rcases hC B hB δ β₀ β ⟨h0, h1, h2, h3⟩ (fun i ↦ ⟨h0, h1, (h4 i).1, (h4 i).2⟩) with h | h
  · exact Or.inl h
  · right
    set X := ‖σ β₀ + ∑ i, σ (β i) * ℓ i‖
    have hpos : (0 : ℝ) < B ^ (C + 1) := pow_pos (by linarith) _
    rw [show -((C : ℝ) + 1) = -((C + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (by linarith), Real.rpow_natCast]
    have hlt : 1 < X * B ^ (C + 1) := by
      rw [pow_succ, ← mul_assoc]
      nlinarith
    calc (B ^ (C + 1))⁻¹ = (B ^ (C + 1))⁻¹ * 1 := (mul_one _).symm
      _ < (B ^ (C + 1))⁻¹ * (X * B ^ (C + 1)) := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hpos)
      _ = X := by rw [mul_comm X, inv_mul_cancel_left₀ hpos.ne']

end Matveev.Baker
