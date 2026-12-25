module

public import Matveev.Thm22MidNumerics
public import Matveev.Cramer
public import Matveev.Cited.MatveevRelations
public import Matveev.LiouvilleForm
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Localization.Module

/-!
# Theorem 2.2 in the mixed case `1 < r < n` ([M] §21)

Blueprint M6b2d. Let `r = dim_ℚ span(ln α_j)`, `1 < r < n`, all `A_j ≥ 0.16`, `b_{j₀} ≠ 0`.

1. **Liouville reduction.** If `(D + 1) ln 2 + Σ |b_j| A_j` is below the target `T`, Liouville
   (`liouville_form`) suffices. Otherwise `T ≤ 2n B A_{j₀}` (`T ≥ 2(D + 1) ln 2`, `T_ge`).
2. **A basis `S`** of the logarithms: a maximal independent set `S₀` among the indices `≠ j₀`.
   * Case A, `ln α_{j₀} ∈ span(S₀)`: `S = S₀` (so `j₀ ∉ S`), and the small relations (21.5) are
     taken for all `n` logarithms.
   * Case B, `ln α_{j₀}` essential: `S = S₀ ∪ {j₀}`, and the relations (21.5) are taken for the
     `n − 1` logarithms other than `j₀` (rank `r − 1`). They do not involve `j₀`, so the weight
     `A_{j₀}` cancels from the new height parameter `B'`.
3. **Cramer** (`cramer_reduction`): `Δ Λ = Λ' = Σ_{j ∈ S} b'_j ln α_j` with `Δ ≠ 0`.
4. **Theorem 2.1** (`matveev_thm21`) for `Λ'`, and `ln |Λ| = ln |Λ'| − ln |Δ|` with
   `ln |Δ| ≤ W₀(B')` (`mid_finish`).
5. The constants: `mid_numeric`.
-/

@[expose] public section

open NumberField Height Real Finset Module

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

set_option maxHeartbeats 400000 in
-- one assembly of explicit facts
/-- The common end of both cases: Theorem 2.1 for the reduced form `Λ' = Δ Λ`, and the
constants. -/
theorem mid_finish (σ : K →+* ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → K) (ℓ : ι → ℂ) (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j))
    (hreal : chi σ = 1 → ∀ j, (ℓ j).im = 0)
    (b : ι → ℤ) (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j ∧ 0.16 ≤ A j)
    (j₀ : ι) (B : ℝ) (hB1 : 1 ≤ B) (hΛ : ∑ j, (b j : ℂ) * ℓ j ≠ 0)
    (S : Finset ι) (hSind : LinearIndependent ℤ (fun j : S ↦ ℓ j)) {r k : ℕ}
    (hS : S.card = r) (hn : Fintype.card ι = r + k) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (Δ : ℤ) (b' : ι → ℤ) (hΔ0 : Δ ≠ 0) (hb'S : ∀ j, j ∉ S → b' j = 0)
    (hsum : ∑ j, (b' j : ℂ) * ℓ j = Δ * ∑ j, (b j : ℂ) * ℓ j)
    (j₀' : ι) (hj₀' : j₀' ∈ S) (hb'j₀' : b' j₀' ≠ 0) (B' : ℝ) (hB'1 : 1 ≤ B')
    (hBw' : ∀ j, (|b' j| : ℝ) * A j ≤ B' * A j₀') (hΔB' : (|Δ| : ℝ) ≤ B')
    (μ lam : ℝ) (hμ : 0 < μ) (hlμ : log μ ≤ lam) (hl0 : 0 ≤ lam)
    (h2 : (∏ j ∈ S, A j) * lam ≤ 6.25 ^ k * ∏ j, A j)
    (h3 : B' ≤ max 1 (6.25 ^ k * (k + 1).factorial * Crel (Fintype.card ι) r (finrank ℚ K) * B *
      ((∏ j, A j) / A j₀) * μ))
    (hL : Cn (Fintype.card ι) (chi σ) * max 1 ((Fintype.card ι : ℝ) / 6) *
        C0 (Fintype.card ι) (finrank ℚ K) * W0 B (finrank ℚ K) *
        (finrank ℚ K : ℝ) ^ 2 * ∏ j, A j ≤ 2 * Fintype.card ι * (B * A j₀)) :
    -(Cn (Fintype.card ι) (chi σ) * max 1 ((Fintype.card ι : ℝ) / 6) *
        C0 (Fintype.card ι) (finrank ℚ K) * W0 B (finrank ℚ K) *
        (finrank ℚ K : ℝ) ^ 2 * ∏ j, A j)
      < log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  set D : ℝ := (finrank ℚ K : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast finrank_pos
  have hA16 : ∀ j, 0.16 ≤ A j := fun j ↦ (hA j).2.2
  have hA0 : ∀ j, 0 < A j := fun j ↦ (by norm_num : (0 : ℝ) < 0.16).trans_le (hA16 j)
  -- Theorem 2.1 for the `r` independent logarithms
  have h21 := matveev_thm21 σ (ι := S) (fun j ↦ α j) (fun j ↦ ℓ j) (fun j ↦ hℓ j) hSind
    (fun h j ↦ hreal h j) (fun j ↦ b' j) (fun j ↦ A j) (fun j ↦ ⟨(hA j).1, (hA j).2.1⟩) ⟨j₀', hj₀'⟩
    hb'j₀' B' hB'1
    (fun j ↦ hBw' j)
  rw [← hD, Fintype.card_coe, hS, prod_coe_sort S A] at h21
  have hsumS : ∑ j : S, (b' j : ℂ) * ℓ j = ∑ j, (b' j : ℂ) * ℓ j := by
    rw [sum_coe_sort S (fun j ↦ (b' j : ℂ) * ℓ j)]
    exact sum_subset (subset_univ S) fun j _ hj ↦ by simp [hb'S j hj]
  have hΔ1 : (1 : ℝ) ≤ |(Δ : ℝ)| := by exact_mod_cast Int.one_le_abs hΔ0
  rw [hsumS, hsum, norm_mul, Complex.norm_intCast,
    log_mul (by positivity) (norm_ne_zero_iff.mpr hΛ)] at h21
  -- `ln |Δ| ≤ W₀(B')`
  have hlogΔ : log |(Δ : ℝ)| ≤ W0 B' D := by
    have h1 : log |(Δ : ℝ)| ≤ log B' := log_le_log (by linarith) hΔB'
    have h2 := W0_mul_left (c := B') (B := 1) (by linarith) one_pos hD1
    rw [mul_one] at h2
    have h3 := W0_ge_one (le_refl 1) hD1
    linarith
  -- the constants
  have hΩA := A_mul_le_prod A hA16 j₀
  have hΩS : 0.16 ^ r ≤ ∏ j ∈ S, A j := by
    have := pow_card_le_prod_real S A (by norm_num) (fun j _ ↦ hA16 j); rwa [hS] at this
  have h1 : ∏ j ∈ S, A j ≤ 6.25 ^ k * ∏ j, A j := by
    rw [← prod_mul_prod_compl S A]
    have hc : 0.16 ^ k ≤ ∏ j ∈ Sᶜ, A j := by
      have := pow_card_le_prod_real Sᶜ A (by norm_num) (fun j _ ↦ hA16 j)
      rwa [card_compl, hS, hn, Nat.add_sub_cancel_left] at this
    have hS0 : 0 ≤ ∏ j ∈ S, A j := prod_nonneg fun j _ ↦ (hA0 j).le
    have h6 : (6.25 : ℝ) ^ k * 0.16 ^ k = 1 := by rw [← mul_pow]; norm_num
    calc ∏ j ∈ S, A j = (∏ j ∈ S, A j) * (6.25 ^ k * 0.16 ^ k) := by rw [h6, mul_one]
      _ ≤ (∏ j ∈ S, A j) * (6.25 ^ k * ∏ j ∈ Sᶜ, A j) := by gcongr
      _ = _ := by ring
  have hnum := mid_numeric (chi_eq_one_or_two σ) hn hr hk hD1 hB1 (hA0 j₀) hΩA hΩS h1 hμ hlμ
    hl0 h2 hB'1 h3 hL
  have e : (Cn r (chi σ) * C0 r D * D ^ 2 * ∏ j ∈ S, A j + 1) * W0 B' D =
      Cn r (chi σ) * C0 r D * W0 B' D * D ^ 2 * ∏ j ∈ S, A j + W0 B' D := by ring
  linarith

set_option maxHeartbeats 400000 in
-- one assembly of explicit facts
/-- **Case A** (`j₀ ∉ S`): the small relations for all `n` logarithms. -/
theorem mid_caseA (σ : K →+* ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → K) (ℓ : ι → ℂ) (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hℓ0 : ∀ j, ℓ j ≠ 0)
    (hreal : chi σ = 1 → ∀ j, (ℓ j).im = 0)
    (b : ι → ℤ) (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j ∧ 0.16 ≤ A j)
    (j₀ : ι) (B : ℝ) (hB1 : 1 ≤ B) (hBw : ∀ j, (|b j| : ℝ) * A j ≤ B * A j₀)
    (hΛ : ∑ j, (b j : ℂ) * ℓ j ≠ 0)
    (S : Finset ι) (hj₀S : j₀ ∉ S) (hSind : LinearIndependent ℚ (fun j : S ↦ ℓ j)) {r k : ℕ}
    (hrank : finrank ℚ (Submodule.span ℚ (Set.range ℓ)) = r)
    (hS : S.card = r) (hn : Fintype.card ι = r + k) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hL : Cn (Fintype.card ι) (chi σ) * max 1 ((Fintype.card ι : ℝ) / 6) *
        C0 (Fintype.card ι) (finrank ℚ K) * W0 B (finrank ℚ K) *
        (finrank ℚ K : ℝ) ^ 2 * ∏ j, A j ≤ 2 * Fintype.card ι * (B * A j₀)) :
    -(Cn (Fintype.card ι) (chi σ) * max 1 ((Fintype.card ι : ℝ) / 6) *
        C0 (Fintype.card ι) (finrank ℚ K) * W0 B (finrank ℚ K) *
        (finrank ℚ K : ℝ) ^ 2 * ∏ j, A j)
      < log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  set D : ℝ := (finrank ℚ K : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast finrank_pos
  have hA16 : ∀ j, 0.16 ≤ A j := fun j ↦ (hA j).2.2
  have hA0 : ∀ j, 0 < A j := fun j ↦ (by norm_num : (0 : ℝ) < 0.16).trans_le (hA16 j)
  have hSindZ : LinearIndependent ℤ (fun j : S ↦ ℓ j) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mpr hSind
  obtain ⟨m, X, hm, hrel, hX0, hX, hP⟩ := matveev_small_relations σ α ℓ hℓ hℓ0 A
    (fun j ↦ ⟨(hA j).1, (hA j).2.1⟩) r hrank (by omega)
  rw [← hD] at hP
  have hcard : Fintype.card (Fin (Fintype.card ι - r)) = Fintype.card {j // j ∉ S} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, hS]
  have hXb : 0 ≤ B * A j₀ := by have := hA0 j₀; positivity
  obtain ⟨Δ, b', hΔ0, hb'S, hsum, hΔ, hb', -⟩ :=
    cramer_reduction ℓ S hSindZ m hm hrel hcard A hA0 X hX0 hX b (B * A j₀) hXb hBw
  have hkk : Fintype.card (Fin (Fintype.card ι - r)) = k := by rw [Fintype.card_fin]; omega
  rw [hkk] at hΔ hb'
  -- the complement of `S`
  have hj₀c : j₀ ∈ Sᶜ := mem_compl.mpr hj₀S
  have hΩc : A j₀ * 0.16 ^ (k - 1) ≤ ∏ j ∈ Sᶜ, A j := by
    rw [← mul_prod_erase Sᶜ A hj₀c]
    refine mul_le_mul_of_nonneg_left ?_ (hA0 j₀).le
    have := pow_card_le_prod_real (Sᶜ.erase j₀) A (by norm_num) (fun j _ ↦ hA16 j)
    rwa [card_erase_of_mem hj₀c, card_compl, hS, hn, Nat.add_sub_cancel_left] at this
  have hΩc0 : 0 < ∏ j ∈ Sᶜ, A j := prod_pos fun j _ ↦ hA0 j
  have hsplit : ∏ j, A j = (∏ j ∈ S, A j) * ∏ j ∈ Sᶜ, A j := (prod_mul_prod_compl S A).symm
  set Ωc := ∏ j ∈ Sᶜ, A j with hΩcdef
  set P := ∏ i, X i with hPdef
  have hP0 : 0 ≤ P := prod_nonneg fun i _ ↦ hX0 i
  have h6k : (6.25 : ℝ) ^ k * 0.16 ^ (k - 1) = 6.25 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_comm _ (6.25 : ℝ), mul_assoc, ← mul_pow]; norm_num
  have h5 : 6.25 * A j₀ ≤ 6.25 ^ k * Ωc := by
    have := mul_le_mul_of_nonneg_left hΩc (by positivity : (0 : ℝ) ≤ 6.25 ^ k)
    calc 6.25 * A j₀ = (6.25 ^ k * 0.16 ^ (k - 1)) * A j₀ := by rw [h6k]
      _ = 6.25 ^ k * (A j₀ * 0.16 ^ (k - 1)) := by ring
      _ ≤ _ := this
  -- a nonzero coefficient of the reduced form
  obtain ⟨j₀', hj₀'⟩ : ∃ j, b' j ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : (Δ : ℂ) * ∑ j, (b j : ℂ) * ℓ j = 0 := by rw [← hsum]; simp [h]
    exact hΛ ((mul_eq_zero.mp h0).resolve_left (by exact_mod_cast hΔ0))
  have hj₀'S : j₀' ∈ S := by
    by_contra h; exact hj₀' (hb'S _ h)
  -- the height parameter of the reduced form
  have hfac : (0 : ℝ) < (k + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  set Y := ((k + 1).factorial : ℝ) * (B * A j₀) * P / Ωc with hY
  have hY0 : 0 ≤ Y := by positivity
  set B' := max 1 (6.25 * Y) with hB'
  have hB'1 : 1 ≤ B' := le_max_left _ _
  have hB'Y : 6.25 * Y ≤ B' := le_max_right _ _
  have hBw' : ∀ j, (|b' j| : ℝ) * A j ≤ B' * A j₀' := by
    intro j
    have h1 : (|b' j| : ℝ) * A j ≤ Y := by
      rw [hY, le_div_iff₀ hΩc0]; exact hb' j
    have h2 : Y ≤ B' * A j₀' := by
      have h3 := hA16 j₀'
      have h4 : Y = 6.25 * Y * 0.16 := by ring
      rw [h4]
      exact mul_le_mul hB'Y h3 (by norm_num) (by linarith)
    linarith
  have hΔB' : (|Δ| : ℝ) ≤ B' := by
    have h1 : (|Δ| : ℝ) ≤ (k.factorial : ℝ) * P / Ωc := by rw [le_div_iff₀ hΩc0]; exact hΔ
    have hkf : (k.factorial : ℝ) ≤ (k + 1).factorial := by
      exact_mod_cast Nat.factorial_le (by omega)
    have h6 : 1 ≤ 6.25 * (B * A j₀) := by have := hA16 j₀; nlinarith
    have h2 : (k.factorial : ℝ) * P ≤ 6.25 * ((k + 1).factorial * (B * A j₀) * P) := by
      have : (k.factorial : ℝ) ≤ (k + 1).factorial * (6.25 * (B * A j₀)) :=
        hkf.trans (le_mul_of_one_le_right hfac.le h6)
      have := mul_le_mul_of_nonneg_right this hP0
      linarith
    have h3 : (k.factorial : ℝ) * P / Ωc ≤ 6.25 * Y := by
      rw [hY, mul_div_assoc']
      exact div_le_div_of_nonneg_right h2 hΩc0.le
    linarith
  -- the inputs of `mid_numeric`
  have hlam0 : 0 ≤ log (6.25 * A j₀) := log_nonneg (by have := hA16 j₀; linarith)
  have hlμ : log (A j₀) ≤ log (6.25 * A j₀) :=
    log_le_log (hA0 j₀) (by have := hA0 j₀; linarith)
  have h2 : (∏ j ∈ S, A j) * log (6.25 * A j₀) ≤ 6.25 ^ k * ∏ j, A j := by
    have hlog : log (6.25 * A j₀) ≤ 6.25 * A j₀ := by
      have := log_le_sub_one_of_pos (by have := hA0 j₀; positivity : (0 : ℝ) < 6.25 * A j₀)
      linarith
    have hS0 : 0 ≤ ∏ j ∈ S, A j := prod_nonneg fun j _ ↦ (hA0 j).le
    rw [hsplit]
    calc (∏ j ∈ S, A j) * log (6.25 * A j₀) ≤ (∏ j ∈ S, A j) * (6.25 * A j₀) :=
          mul_le_mul_of_nonneg_left hlog hS0
      _ ≤ (∏ j ∈ S, A j) * (6.25 ^ k * Ωc) := mul_le_mul_of_nonneg_left h5 hS0
      _ = _ := by ring
  have h3 : B' ≤ max 1 (6.25 ^ k * (k + 1).factorial * Crel (Fintype.card ι) r D * B *
      ((∏ j, A j) / A j₀) * A j₀) := by
    refine max_le_max le_rfl ?_
    have hc0 : 0 ≤ Crel (Fintype.card ι) r D := (Crel_pos _ r (by omega) hD1).le
    have hre : 6.25 ^ k * ((k + 1).factorial : ℝ) * Crel (Fintype.card ι) r D * B *
        ((∏ j, A j) / A j₀) * A j₀ =
        6.25 ^ k * ((k + 1).factorial : ℝ) * Crel (Fintype.card ι) r D * B * ∏ j, A j := by
      rw [mul_assoc _ ((∏ j, A j) / A j₀), div_mul_cancel₀ _ (hA0 j₀).ne']
    rw [hre, hY, mul_div_assoc', div_le_iff₀ hΩc0]
    have hΩ0 : 0 ≤ ∏ j, A j := prod_nonneg fun j _ ↦ (hA0 j).le
    have e1 : 6.25 * (((k + 1).factorial : ℝ) * (B * A j₀) * P) ≤
        6.25 * ((k + 1).factorial * (B * A j₀) * (Crel (Fintype.card ι) r D * ∏ j, A j)) := by
      gcongr
    have e3 : ((k + 1).factorial * Crel (Fintype.card ι) r D * B * ∏ j, A j) * (6.25 * A j₀) ≤
        ((k + 1).factorial * Crel (Fintype.card ι) r D * B * ∏ j, A j) * (6.25 ^ k * Ωc) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    calc 6.25 * (((k + 1).factorial : ℝ) * (B * A j₀) * P) ≤ _ := e1
      _ = ((k + 1).factorial * Crel (Fintype.card ι) r D * B * ∏ j, A j) * (6.25 * A j₀) := by
          ring
      _ ≤ _ := e3
      _ = _ := by ring
  exact mid_finish σ α ℓ hℓ hreal b A hA j₀ B hB1 hΛ S hSindZ hS hn hr hk Δ b' hΔ0 hb'S hsum j₀'
    hj₀'S hj₀' B' hB'1 hBw' hΔB' (A j₀) (log (6.25 * A j₀)) (hA0 j₀) hlμ hlam0 h2 h3 hL

set_option maxHeartbeats 400000 in
-- one assembly of explicit facts
/-- **Case B** (`ln α_{j₀}` essential, `S = S₀ ∪ {j₀}`): the small relations for the logarithms
other than `j₀`. -/
theorem mid_caseB (σ : K →+* ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → K) (ℓ : ι → ℂ) (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hℓ0 : ∀ j, ℓ j ≠ 0)
    (hreal : chi σ = 1 → ∀ j, (ℓ j).im = 0)
    (b : ι → ℤ) (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j ∧ 0.16 ≤ A j)
    (j₀ : ι) (B : ℝ) (hB1 : 1 ≤ B) (hBw : ∀ j, (|b j| : ℝ) * A j ≤ B * A j₀)
    (hΛ : ∑ j, (b j : ℂ) * ℓ j ≠ 0) (hb0 : b j₀ ≠ 0)
    (S : Finset ι) (hj₀S : j₀ ∈ S) (hSind : LinearIndependent ℚ (fun j : S ↦ ℓ j)) {r k : ℕ}
    (hrank' : finrank ℚ (Submodule.span ℚ (Set.range (fun j : {j // j ≠ j₀} ↦ ℓ j))) = r - 1)
    (hS : S.card = r) (hn : Fintype.card ι = r + k) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hL : Cn (Fintype.card ι) (chi σ) * max 1 ((Fintype.card ι : ℝ) / 6) *
        C0 (Fintype.card ι) (finrank ℚ K) * W0 B (finrank ℚ K) *
        (finrank ℚ K : ℝ) ^ 2 * ∏ j, A j ≤ 2 * Fintype.card ι * (B * A j₀)) :
    -(Cn (Fintype.card ι) (chi σ) * max 1 ((Fintype.card ι : ℝ) / 6) *
        C0 (Fintype.card ι) (finrank ℚ K) * W0 B (finrank ℚ K) *
        (finrank ℚ K : ℝ) ^ 2 * ∏ j, A j)
      < log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  set D : ℝ := (finrank ℚ K : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast finrank_pos
  have hA16 : ∀ j, 0.16 ≤ A j := fun j ↦ (hA j).2.2
  have hA0 : ∀ j, 0 < A j := fun j ↦ (by norm_num : (0 : ℝ) < 0.16).trans_le (hA16 j)
  have hSindZ : LinearIndependent ℤ (fun j : S ↦ ℓ j) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mpr hSind
  have hcard' : Fintype.card {j // j ≠ j₀} = Fintype.card ι - 1 := by
    have h1 := Fintype.card_subtype_compl (fun j : ι ↦ j = j₀)
    have h2 := Fintype.card_subtype_eq j₀
    have h3 : Fintype.card {j // j ≠ j₀} = Fintype.card {j // ¬ j = j₀} :=
      Fintype.card_congr (Equiv.refl _)
    omega
  -- small relations among the logarithms other than `j₀`
  obtain ⟨m', X, hm', hrel', hX0, hX', hP'⟩ := matveev_small_relations σ
    (ι := {j // j ≠ j₀}) (fun j ↦ α j) (fun j ↦ ℓ j) (fun j ↦ hℓ j) (fun j ↦ hℓ0 j) (fun j ↦ A j)
    (fun j ↦ ⟨(hA j).1, (hA j).2.1⟩) (r - 1) hrank' (by omega)
  have hCeq : Crel (Fintype.card {j // j ≠ j₀}) (r - 1) D = Crel (Fintype.card ι - 1) (r - 1) D := by
    rw [hcard']
  rw [← hD, hCeq] at hP'
  let m : Fin (Fintype.card {j // j ≠ j₀} - (r - 1)) → ι → ℤ := fun i j ↦ if h : j = j₀ then 0 else m' i ⟨j, h⟩
  have hm : LinearIndependent ℤ m := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    refine Fintype.linearIndependent_iff.mp hm' g ?_
    funext j'
    have := congrFun hg j'.1
    simpa [m, j'.2] using this
  have hrel : ∀ i, ∑ j, (m i j : ℂ) * ℓ j = 0 := by
    intro i
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j₀]
    have h1 : ∀ x : {j // j ≠ j₀}, (m i x : ℂ) * ℓ x = (m' i x : ℂ) * ℓ x :=
      fun x ↦ by simp [m, x.2]
    rw [sum_congr rfl fun x _ ↦ h1 x]
    simpa [m] using hrel' i
  have hX : ∀ i j, (|m i j| : ℝ) * A j ≤ X i := by
    intro i j
    by_cases h : j = j₀
    · simp [m, h, hX0 i]
    · simpa [m, h] using hX' i ⟨j, h⟩
  have hcol : ∀ i, m i j₀ = 0 := fun i ↦ by simp [m]
  have hcard : Fintype.card (Fin (Fintype.card {j // j ≠ j₀} - (r - 1))) =
      Fintype.card {j // j ∉ S} := by
    rw [Fintype.card_fin, hcard', Fintype.card_subtype_compl, Fintype.card_coe, hS]
    omega
  have hXb : 0 ≤ B * A j₀ := by have := hA0 j₀; positivity
  obtain ⟨Δ, b', hΔ0, hb'S, hsum, hΔ, hb', hb'col⟩ :=
    cramer_reduction ℓ S hSindZ m hm hrel hcard A hA0 X hX0 hX b (B * A j₀) hXb hBw
  have hkk : Fintype.card (Fin (Fintype.card {j // j ≠ j₀} - (r - 1))) = k := by
    rw [Fintype.card_fin, hcard']; omega
  rw [hkk] at hΔ hb'
  have hb'j₀ : b' j₀ ≠ 0 := by
    rw [hb'col j₀ hcol]; exact mul_ne_zero hΔ0 hb0
  -- the complement of `S`
  have hΩc : 0.16 ^ k ≤ ∏ j ∈ Sᶜ, A j := by
    have := pow_card_le_prod_real Sᶜ A (by norm_num) (fun j _ ↦ hA16 j)
    rwa [card_compl, hS, hn, Nat.add_sub_cancel_left] at this
  have hΩc0 : 0 < ∏ j ∈ Sᶜ, A j := prod_pos fun j _ ↦ hA0 j
  set Ωc := ∏ j ∈ Sᶜ, A j with hΩcdef
  set P := ∏ i, X i with hPdef
  have hP0 : 0 ≤ P := prod_nonneg fun i _ ↦ hX0 i
  have h6k : (6.25 : ℝ) ^ k * 0.16 ^ k = 1 := by rw [← mul_pow]; norm_num
  have hΩc6 : 1 ≤ 6.25 ^ k * Ωc := by
    calc (1 : ℝ) = 6.25 ^ k * 0.16 ^ k := h6k.symm
      _ ≤ 6.25 ^ k * Ωc := mul_le_mul_of_nonneg_left hΩc (by positivity)
  have hprod : ∏ j, A j = A j₀ * ∏ j : {j // j ≠ j₀}, A j := Fintype.prod_eq_mul_prod_subtype_ne A j₀
  -- the height parameter of the reduced form
  have hfac : (0 : ℝ) < (k + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  set Y := ((k + 1).factorial : ℝ) * B * P / Ωc with hY
  have hY0 : 0 ≤ Y := by have := hB1; positivity
  set B' := max 1 Y with hB'
  have hB'1 : 1 ≤ B' := le_max_left _ _
  have hB'Y : Y ≤ B' := le_max_right _ _
  have hBw' : ∀ j, (|b' j| : ℝ) * A j ≤ B' * A j₀ := by
    intro j
    have h1 : (|b' j| : ℝ) * A j ≤ Y * A j₀ := by
      rw [hY, div_mul_eq_mul_div, le_div_iff₀ hΩc0]
      calc (|b' j| : ℝ) * A j * Ωc ≤ ((k + 1).factorial : ℝ) * (B * A j₀) * P := hb' j
        _ = _ := by ring
    exact h1.trans (mul_le_mul_of_nonneg_right hB'Y (hA0 j₀).le)
  have hΔB' : (|Δ| : ℝ) ≤ B' := by
    have h1 : (|Δ| : ℝ) ≤ (k.factorial : ℝ) * P / Ωc := by rw [le_div_iff₀ hΩc0]; exact hΔ
    have hkf : (k.factorial : ℝ) ≤ (k + 1).factorial * B := by
      have : (k.factorial : ℝ) ≤ (k + 1).factorial := by
        exact_mod_cast Nat.factorial_le (by omega)
      exact this.trans (le_mul_of_one_le_right hfac.le hB1)
    have h3 : (k.factorial : ℝ) * P / Ωc ≤ Y := by
      rw [hY]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkf hP0) hΩc0.le
    linarith
  -- the inputs of `mid_numeric`
  have h3 : B' ≤ max 1 (6.25 ^ k * (k + 1).factorial * Crel (Fintype.card ι) r D * B *
      ((∏ j, A j) / A j₀) * 1) := by
    refine max_le_max le_rfl ?_
    have hc0 : 0 ≤ Crel (Fintype.card ι - 1) (r - 1) D :=
      (Crel_pos _ _ (by omega) hD1).le
    have hmono := Crel_mono (n := Fintype.card ι) (r := r) (by omega) (by omega) hD1
    have hΩ' : ∏ j : {j // j ≠ j₀}, A j = (∏ j, A j) / A j₀ := by
      rw [hprod, mul_div_cancel_left₀ _ (hA0 j₀).ne']
    rw [hΩ'] at hP'
    have hQ0 : 0 ≤ (∏ j, A j) / A j₀ := div_nonneg (prod_nonneg fun j _ ↦ (hA0 j).le) (hA0 j₀).le
    rw [hY, div_le_iff₀ hΩc0]
    calc ((k + 1).factorial : ℝ) * B * P
        ≤ (k + 1).factorial * B * (Crel (Fintype.card ι - 1) (r - 1) D * ((∏ j, A j) / A j₀)) := by
          gcongr
      _ ≤ (k + 1).factorial * B * (Crel (Fintype.card ι) r D * ((∏ j, A j) / A j₀)) := by
          gcongr
      _ = (k + 1).factorial * B * (Crel (Fintype.card ι) r D * ((∏ j, A j) / A j₀)) * 1 := by ring
      _ ≤ (k + 1).factorial * B * (Crel (Fintype.card ι) r D * ((∏ j, A j) / A j₀)) *
            (6.25 ^ k * Ωc) := mul_le_mul_of_nonneg_left hΩc6
              (mul_nonneg (mul_nonneg hfac.le (by linarith))
                (mul_nonneg (Crel_pos _ r (by omega) hD1).le hQ0))
      _ = _ := by ring
  have h2 : (∏ j ∈ S, A j) * 0 ≤ 6.25 ^ k * ∏ j, A j := by
    rw [mul_zero]; exact mul_nonneg (by positivity) (prod_nonneg fun j _ ↦ (hA0 j).le)
  exact mid_finish σ α ℓ hℓ hreal b A hA j₀ B hB1 hΛ S hSindZ hS hn hr hk Δ b' hΔ0 hb'S hsum j₀
    hj₀S hb'j₀ B' hB'1 hBw' hΔB' 1 0 one_pos (by simp) le_rfl h2 h3 hL

/-- **Theorem 2.2 in the mixed case `1 < r < n`** (with `b_{j₀} ≠ 0`; the case `b_{j₀} = 0` is
reduced to fewer terms in `matveev_thm22`). See the module docstring. -/
theorem matveev_thm22_mid (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hℓ0 : ∀ j, ℓ j ≠ 0)
    (hreal : chi σ = 1 → ∀ j, (ℓ j).im = 0)
    (b : ι → ℤ) (A : ι → ℝ)
    (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j ∧ 0.16 ≤ A j)
    (j₀ : ι) (B : ℝ) (hB1 : 1 ≤ B) (hBw : ∀ j, (|b j| : ℝ) * A j ≤ B * A j₀)
    (hΛ : ∑ j, (b j : ℂ) * ℓ j ≠ 0) (hb0 : b j₀ ≠ 0)
    (hr1 : 1 < finrank ℚ (Submodule.span ℚ (Set.range ℓ)))
    (hrn : finrank ℚ (Submodule.span ℚ (Set.range ℓ)) < Fintype.card ι) :
    -(Cn (Fintype.card ι) (chi σ) * max 1 ((Fintype.card ι : ℝ) / 6) *
        C0 (Fintype.card ι) (finrank ℚ K) * W0 B (finrank ℚ K) *
        (finrank ℚ K : ℝ) ^ 2 * ∏ j, A j)
      < log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  classical
  have hD1 : (1 : ℝ) ≤ (finrank ℚ K : ℝ) := by exact_mod_cast finrank_pos
  have hA16 : ∀ j, 0.16 ≤ A j := fun j ↦ (hA j).2.2
  -- the Liouville reduction
  by_cases hlv : ((finrank ℚ K : ℝ) + 1) * log 2 + ∑ j, |(b j : ℝ)| * A j <
      Cn (Fintype.card ι) (chi σ) * max 1 ((Fintype.card ι : ℝ) / 6) *
        C0 (Fintype.card ι) (finrank ℚ K) * W0 B (finrank ℚ K) *
        (finrank ℚ K : ℝ) ^ 2 * ∏ j, A j
  · have := liouville_form σ α ℓ hℓ b A (fun j ↦ (hA j).1) hΛ
    linarith
  push Not at hlv
  have hT2 := T_ge (chi_eq_one_or_two σ) (Fintype.card_pos_iff.mpr ⟨j₀⟩) hD1 hB1 (hA16 j₀)
    (A_mul_le_prod A hA16 j₀)
  have hsb : ∑ j, |(b j : ℝ)| * A j ≤ Fintype.card ι * (B * A j₀) := by
    have := sum_le_sum (fun j (_ : j ∈ univ) ↦ hBw j)
    rwa [sum_const, card_univ, nsmul_eq_mul] at this
  have hL : Cn (Fintype.card ι) (chi σ) * max 1 ((Fintype.card ι : ℝ) / 6) *
      C0 (Fintype.card ι) (finrank ℚ K) * W0 B (finrank ℚ K) *
      (finrank ℚ K : ℝ) ^ 2 * ∏ j, A j ≤ 2 * Fintype.card ι * (B * A j₀) := by
    linarith
  -- a maximal independent set among the indices `≠ j₀`
  obtain ⟨b₀, hb₀t, -, hspan, hind₀⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ ℓ) (Set.empty_subset ({j₀}ᶜ : Set ι))
  set S₀ : Finset ι := b₀.toFinset with hS₀def
  have hS₀ : (S₀ : Set ι) = b₀ := Set.coe_toFinset b₀
  have hj₀b₀ : j₀ ∉ b₀ := fun h ↦ (Set.mem_compl_singleton_iff.mp (hb₀t h)) rfl
  have hj₀S₀ : j₀ ∉ S₀ := by rw [Set.mem_toFinset]; exact hj₀b₀
  have hind₀' : LinearIndependent ℚ (fun j : S₀ ↦ ℓ j) := by rw [← hS₀] at hind₀; exact hind₀
  have hspan₀ : ∀ j, j ≠ j₀ → ℓ j ∈ Submodule.span ℚ (ℓ '' b₀) := fun j hj ↦
    hspan ⟨j, Set.mem_compl_singleton_iff.mpr hj, rfl⟩
  have hfin : ∀ (T : Finset ι), LinearIndependent ℚ (fun j : T ↦ ℓ j) →
      finrank ℚ (Submodule.span ℚ (ℓ '' (T : Set ι))) = T.card := by
    intro T hT
    have := finrank_span_eq_card hT
    have himg : Set.range (fun j : T ↦ ℓ j) = ℓ '' (T : Set ι) := by ext x; simp
    rwa [Fintype.card_coe, himg] at this
  set r := finrank ℚ (Submodule.span ℚ (Set.range ℓ)) with hrdef
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = r + k := ⟨Fintype.card ι - r, by omega⟩
  by_cases hess : ℓ j₀ ∈ Submodule.span ℚ (ℓ '' b₀)
  · -- Case A
    have heq : Submodule.span ℚ (ℓ '' b₀) = Submodule.span ℚ (Set.range ℓ) := by
      refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
        (Submodule.span_le.mpr ?_)
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = j₀
      · subst hj; exact hess
      · exact hspan₀ j hj
    have hS : S₀.card = r := by rw [← hfin S₀ hind₀', hS₀, heq]
    exact mid_caseA σ α ℓ hℓ hℓ0 hreal b A hA j₀ B hB1 hBw hΛ S₀ hj₀S₀ hind₀' rfl hS hk
      (by omega) (by omega) hL
  · -- Case B
    have hindS : LinearIndepOn ℚ ℓ (insert j₀ b₀) := (linearIndepOn_insert hj₀b₀).mpr ⟨hind₀, hess⟩
    set S : Finset ι := insert j₀ S₀ with hSdef
    have hScoe : (S : Set ι) = insert j₀ b₀ := by rw [hSdef, coe_insert, hS₀]
    have hindS' : LinearIndependent ℚ (fun j : S ↦ ℓ j) := by rw [← hScoe] at hindS; exact hindS
    have heq : Submodule.span ℚ (ℓ '' (insert j₀ b₀)) = Submodule.span ℚ (Set.range ℓ) := by
      refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
        (Submodule.span_le.mpr ?_)
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = j₀
      · subst hj; exact Submodule.subset_span ⟨j, Set.mem_insert _ _, rfl⟩
      · exact Submodule.span_mono (Set.image_mono (Set.subset_insert _ _)) (hspan₀ j hj)
    have hS : S.card = r := by rw [← hfin S hindS', hScoe, heq]
    have hS₀card : S.card = S₀.card + 1 := card_insert_of_notMem hj₀S₀
    have hrank' : finrank ℚ (Submodule.span ℚ (Set.range (fun j : {j // j ≠ j₀} ↦ ℓ j))) =
        r - 1 := by
      have : Submodule.span ℚ (Set.range (fun j : {j // j ≠ j₀} ↦ ℓ j)) =
          Submodule.span ℚ (ℓ '' b₀) := by
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
        · rintro _ ⟨j, rfl⟩; exact hspan₀ j j.2
        · rintro _ ⟨j, hj, rfl⟩
          exact ⟨⟨j, Set.mem_compl_singleton_iff.mp (hb₀t hj)⟩, rfl⟩
      rw [this, ← hS₀, hfin S₀ hind₀']
      omega
    exact mid_caseB σ α ℓ hℓ hℓ0 hreal b A hA j₀ B hB1 hBw hΛ hb0 S (mem_insert_self j₀ S₀) hindS'
      hrank' hS hk (by omega) (by omega) hL

end Matveev
