import SLC.Paper.UniformComplete
import SLC.Paper.PolyaAndDepthComplete
import SLC.Paper.Lemma33Complete
import SLC.Paper.DecisionComplexity
import SLC.Paper.SaturatedCriterion
import SLC.Paper.SaturatedUpper

/-!
# Quantitative Sufficiency (Theorem 24), Bounded Deletion Traces (Theorem 27),
and Polynomial-Space Cutoffs (Theorems 31, 32, Lemma 33)

This module unifies the quantitative estimates across Lemmas 25-26, Theorems 24,
27, 31, 32, and Lemma 33:

1. **Quantitative Bernstein-Pólya Degree Cutoff & Vector Bernstein Bridge**:
   - Linear bit-width bounds `polyaBitWidth` and `polyaSpecializedBitWidth`
     for `cutoffN_general` and `cutoffN` when grid parameters `(D, H, ρ⁻¹, δ⁻¹, ε⁻¹)`
     are bounded by powers of two.
   - Connection to `UniformComplete.lemma25_complete` endpoint stability radii
     (`lemma25EndpointRadiusBits`).
   - Vector-valued componentwise Bernstein averaging `i ↦ Averaging.average N D (b i)`
     bridging to `Dual.PolyKernel` over `ℝ` and (via `BernsteinRat.rat_poly`) over `ℚ`,
     together with a clean discharge of `IntegerLift.Degree24` from a quantitative
     local Bernstein-grid hypothesis.

2. **Bounded Deletion-Trace Certificates & LP Test Polynomial Bounds (Theorem 27)**:
   - Finite serialized representation `DeletionTrace s` matching `Saturated.Run`,
     with length `≤ s`, round-trip serialization `encode` / `decode`, and
     polynomial bit-width bound `theorem27TraceBitsPoly`.
   - Explicit `Polynomial ℕ` bound `theorem27TestBitsPoly` on all `Uniform.lemma25_complete`
     LP block test polynomials (`phiLP` and `etaLP`) in `(encodePackedRows ⟨n, r, P⟩).length`,
     plus fixed-dimension `n` affine bit-width and `O_n(r^{2n+3})` basis-subset count bounds.

3. **Quantitative Cutoff Package for Theorem 31, Lemma 33, and Theorem 32**:
   - `theorem31_numbered_lemma25_polyBounded`: `Polynomial ℕ` bounds on `lemma25`
     test polynomials and `DeletionTrace` encodings on Theorem 31's extended `numbered`
     matrix `Q`, plus fixed-dimension `n` affine bit-width bounds.
   - `theorem32_lemma33_polynomial_space_cutoff`: unified polynomial-space cutoff
     combining `IntegerLiftMidpoint.time_of_degree`, `Lemma33Complete.paperPolyaCutoff_polyExp_bound`,
     and `Decision.theorem32_spaceCutoff_polyBounded`.
-/

namespace SLC.Quantitative24

open Finset Matrix Polynomial
open SLC.Complexity SLC.Complexity.Decision
open SLC.Saturated SLC.Saturated.Averaging
open SLC.Uniform SLC.IntegerLift

/-! ## 1. Quantitative Bernstein-Pólya Degree Cutoff & Vector Bernstein Bridge -/

section PolyaBitWidth

/-- Linear bit-width bounding `cutoffN_general D H ρ δ ε + D` when
`D ≤ 2 ^ wD`, `H ≤ 2 ^ wH`, `2 ^ (-wRho) ≤ ρ`, `2 ^ (-wDelta) ≤ δ`, and `2 ^ (-wEps) ≤ 2 * ε`. -/
def polyaBitWidth (wD wH wRho wDelta wEps : ℕ) : ℕ :=
  2 * wD + 2 * wH + wRho + wDelta + 2 * wEps + 5

/-- Linear bit-width bounding `cutoffN D H ρ ε + D` when `δ = H⁻¹`. -/
def polyaSpecializedBitWidth (wD wH wRho wEps : ℕ) : ℕ :=
  2 * wD + 2 * wH + wRho + 2 * wEps + 5

theorem polyaBitWidth_linear (wD wH wRho wDelta wEps : ℕ) :
    polyaBitWidth wD wH wRho wDelta wEps =
      2 * wD + 2 * wH + wRho + wDelta + 2 * wEps + 5 := rfl

theorem polyaSpecializedBitWidth_linear (wD wH wRho wEps : ℕ) :
    polyaSpecializedBitWidth wD wH wRho wEps =
      2 * wD + 2 * wH + wRho + 2 * wEps + 5 := rfl

theorem polyaBitWidth_diag_polyBounded :
    PolyBounded (fun m => polyaBitWidth m m m m m) := by
  refine ⟨Polynomial.C 8 * Polynomial.X + Polynomial.C 5, fun m => ?_⟩
  simp only [polyaBitWidth, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  omega

theorem polyaBitWidth_polyBounded :
    ∃ p : Polynomial ℕ, ∀ wD wH wRho wDelta wEps : ℕ,
      polyaBitWidth wD wH wRho wDelta wEps ≤ p.eval (wD + wH + wRho + wDelta + wEps) := by
  refine ⟨Polynomial.C 2 * Polynomial.X + Polynomial.C 5, fun wD wH wRho wDelta wEps => ?_⟩
  simp only [polyaBitWidth, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  omega

theorem polyaSpecializedBitWidth_diag_polyBounded :
    PolyBounded (fun m => polyaSpecializedBitWidth m m m m) := by
  refine ⟨Polynomial.C 7 * Polynomial.X + Polynomial.C 5, fun m => ?_⟩
  simp only [polyaSpecializedBitWidth, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  omega

private theorem inv_le_two_pow_of_zpow_le {x : ℝ} {w : ℕ}
    (h : (2 : ℝ) ^ (-(w : ℤ)) ≤ x) : x⁻¹ ≤ (2 : ℝ) ^ w := by
  have hz : ((2 : ℝ) ^ w)⁻¹ ≤ x := by
    simpa [zpow_neg, zpow_natCast] using h
  have hpow : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  calc
    x⁻¹ ≤ ((2 : ℝ) ^ w)⁻¹⁻¹ := inv_anti₀ (inv_pos.mpr hpow) hz
    _ = (2 : ℝ) ^ w := inv_inv _

private theorem two_pow_real_mono {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private theorem real_D_add_sq_le {D wD : ℕ} (hD : D ≤ 2 ^ wD) :
    (D : ℝ) + (D : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * wD + 1) := by
  have hD' : (D : ℝ) ≤ (2 : ℝ) ^ wD := by exact_mod_cast hD
  have hD1' : (D : ℝ) ≤ (2 : ℝ) ^ (2 * wD) := hD'.trans (two_pow_real_mono (by omega))
  have hD2 : (D : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * wD) := by
    calc
      (D : ℝ) ^ 2 ≤ ((2 : ℝ) ^ wD) ^ 2 := by gcongr
      _ = (2 : ℝ) ^ (2 * wD) := by rw [← pow_mul, mul_comm]
  have h2pow : (2 : ℝ) ^ (2 * wD) + (2 : ℝ) ^ (2 * wD) = (2 : ℝ) ^ (2 * wD + 1) := by
    rw [pow_succ]; ring
  linarith

/-- Explicit exponential bit-width bound on `cutoffN_general D H ρ δ ε + D`. -/
theorem cutoffN_general_add_le_two_pow {D wD wH wRho wDelta wEps : ℕ} {H ρ δ ε : ℝ}
    (hH0 : 0 ≤ H) (hρ0 : 0 < ρ) (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hD : D ≤ 2 ^ wD) (hH : H ≤ (2 : ℝ) ^ wH)
    (hρ : (2 : ℝ) ^ (-(wRho : ℤ)) ≤ ρ) (hδ : (2 : ℝ) ^ (-(wDelta : ℤ)) ≤ δ)
    (hε : (2 : ℝ) ^ (-(wEps : ℤ)) ≤ 2 * ε) :
    cutoffN_general D H ρ δ ε + D ≤ 2 ^ polyaBitWidth wD wH wRho wDelta wEps := by
  let M : ℕ := 2 * wD + 2 * wH + wRho + wDelta + 2 * wEps + 2
  have hbase := cutoffN_general_le (D := D) (H := H) (ρ := ρ) (δ := δ) (ε := ε) hH0 hρ0 hδ0
  have hDr0 : (D : ℝ) ≤ (2 : ℝ) ^ wD := by exact_mod_cast hD
  have hDr : (D : ℝ) ≤ (2 : ℝ) ^ M := hDr0.trans (two_pow_real_mono (by dsimp [M]; omega))
  have hρinv : ρ⁻¹ ≤ (2 : ℝ) ^ wRho := inv_le_two_pow_of_zpow_le hρ
  have hδinv : δ⁻¹ ≤ (2 : ℝ) ^ wDelta := inv_le_two_pow_of_zpow_le hδ
  have hεinv : (2 * ε)⁻¹ ≤ (2 : ℝ) ^ wEps := inv_le_two_pow_of_zpow_le hε
  have ht0 : (2 : ℝ) ≤ (2 : ℝ) ^ M := by
    simpa only [pow_one] using two_pow_real_mono (a := 1) (b := M) (by dsimp [M]; omega)
  have ht1 : 2 * (D : ℝ) * ρ⁻¹ ≤ (2 : ℝ) ^ M := by
    calc
      2 * (D : ℝ) * ρ⁻¹ ≤ 2 * (2 : ℝ) ^ wD * (2 : ℝ) ^ wRho := by gcongr
      _ = (2 : ℝ) ^ (1 + wD + wRho) := by rw [pow_add, pow_add, pow_one]
      _ ≤ (2 : ℝ) ^ M := two_pow_real_mono (by dsimp [M]; omega)
  have ht2 : 2 * H * ((D : ℝ) + (D : ℝ) ^ 2) * δ⁻¹ ≤ (2 : ℝ) ^ M := by
    have hDsq := real_D_add_sq_le hD
    calc
      2 * H * ((D : ℝ) + (D : ℝ) ^ 2) * δ⁻¹
          ≤ 2 * (2 : ℝ) ^ wH * (2 : ℝ) ^ (2 * wD + 1) * (2 : ℝ) ^ wDelta := by
            gcongr
      _ = (2 : ℝ) ^ (1 + wH + (2 * wD + 1) + wDelta) := by
            rw [pow_add, pow_add, pow_add, pow_one]; ring
      _ ≤ (2 : ℝ) ^ M := two_pow_real_mono (by dsimp [M]; omega)
  have ht3 : (H * (2 * ε)⁻¹) ^ 2 ≤ (2 : ℝ) ^ M := by
    calc
      (H * (2 * ε)⁻¹) ^ 2 ≤ ((2 : ℝ) ^ wH * (2 : ℝ) ^ wEps) ^ 2 := by gcongr
      _ = (2 : ℝ) ^ (2 * wH + 2 * wEps) := by rw [← pow_add, ← pow_mul]; ring_nf
      _ ≤ (2 : ℝ) ^ M := two_pow_real_mono (by dsimp [M]; omega)
  have hsum : ((cutoffN_general D H ρ δ ε + D : ℕ) : ℝ) ≤
      (2 : ℝ) ^ polyaBitWidth wD wH wRho wDelta wEps := by
    push_cast
    have h5 : 5 * (2 : ℝ) ^ M ≤ 8 * (2 : ℝ) ^ M := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ M := by positivity
      linarith
    have h8 : 8 * (2 : ℝ) ^ M = (2 : ℝ) ^ polyaBitWidth wD wH wRho wDelta wEps := by
      change 8 * (2 : ℝ) ^ M = (2 : ℝ) ^ (M + 3)
      rw [pow_add]; ring
    linarith
  exact_mod_cast hsum

/-- Specialized exponential bit-width bound for `cutoffN_general` at `ε = objective D b (1/2) / 2`. -/
theorem cutoffN_general_objective_le_two_pow {D wD wH wRho wDelta wObj : ℕ}
    {b : ℕ → ℝ → ℝ} {H ρ δ : ℝ}
    (hH0 : 0 ≤ H) (hρ0 : 0 < ρ) (hδ0 : 0 < δ) (hobj0 : 0 < objective D b (1 / 2))
    (hD : D ≤ 2 ^ wD) (hH : H ≤ (2 : ℝ) ^ wH)
    (hρ : (2 : ℝ) ^ (-(wRho : ℤ)) ≤ ρ) (hδ : (2 : ℝ) ^ (-(wDelta : ℤ)) ≤ δ)
    (hobj : (2 : ℝ) ^ (-(wObj : ℤ)) ≤ objective D b (1 / 2)) :
    cutoffN_general D H ρ δ (objective D b (1 / 2) / 2) + D ≤
      2 ^ polyaBitWidth wD wH wRho wDelta wObj := by
  have hε : (2 : ℝ) ^ (-(wObj : ℤ)) ≤ 2 * (objective D b (1 / 2) / 2) := by
    simpa [mul_div_cancel₀] using hobj
  exact cutoffN_general_add_le_two_pow hH0 hρ0 hδ0 (half_pos hobj0) hD hH hρ hδ hε

/-- Explicit exponential bit-width bound on `cutoffN D H ρ ε + D` (when `δ = H⁻¹`). -/
theorem cutoffN_add_le_two_pow {D wD wH wRho wEps : ℕ} {H ρ ε : ℝ}
    (hH0 : 0 ≤ H) (hρ0 : 0 < ρ) (hε0 : 0 < ε)
    (hD : D ≤ 2 ^ wD) (hH : H ≤ (2 : ℝ) ^ wH)
    (hρ : (2 : ℝ) ^ (-(wRho : ℤ)) ≤ ρ) (hε : (2 : ℝ) ^ (-(wEps : ℤ)) ≤ 2 * ε) :
    cutoffN D H ρ ε + D ≤ 2 ^ polyaSpecializedBitWidth wD wH wRho wEps := by
  let M : ℕ := 2 * wD + 2 * wH + wRho + 2 * wEps + 2
  have hbase := cutoffN_le (D := D) (H := H) (ρ := ρ) (ε := ε) hρ0
  have hDr0 : (D : ℝ) ≤ (2 : ℝ) ^ wD := by exact_mod_cast hD
  have hDr : (D : ℝ) ≤ (2 : ℝ) ^ M := hDr0.trans (two_pow_real_mono (by dsimp [M]; omega))
  have hρinv : ρ⁻¹ ≤ (2 : ℝ) ^ wRho := inv_le_two_pow_of_zpow_le hρ
  have hεinv : (2 * ε)⁻¹ ≤ (2 : ℝ) ^ wEps := inv_le_two_pow_of_zpow_le hε
  have ht0 : (2 : ℝ) ≤ (2 : ℝ) ^ M := by
    simpa only [pow_one] using two_pow_real_mono (a := 1) (b := M) (by dsimp [M]; omega)
  have ht1 : 2 * (D : ℝ) * ρ⁻¹ ≤ (2 : ℝ) ^ M := by
    calc
      2 * (D : ℝ) * ρ⁻¹ ≤ 2 * (2 : ℝ) ^ wD * (2 : ℝ) ^ wRho := by gcongr
      _ = (2 : ℝ) ^ (1 + wD + wRho) := by rw [pow_add, pow_add, pow_one]
      _ ≤ (2 : ℝ) ^ M := two_pow_real_mono (by dsimp [M]; omega)
  have ht2 : H ^ 2 * ((D : ℝ) + (D : ℝ) ^ 2) ≤ (2 : ℝ) ^ M := by
    have hDsq := real_D_add_sq_le hD
    calc
      H ^ 2 * ((D : ℝ) + (D : ℝ) ^ 2)
          ≤ ((2 : ℝ) ^ wH) ^ 2 * (2 : ℝ) ^ (2 * wD + 1) := by gcongr
      _ = (2 : ℝ) ^ (2 * wH + (2 * wD + 1)) := by rw [← pow_mul, mul_comm wH 2, ← pow_add]
      _ ≤ (2 : ℝ) ^ M := two_pow_real_mono (by dsimp [M]; omega)
  have ht3 : (H * (2 * ε)⁻¹) ^ 2 ≤ (2 : ℝ) ^ M := by
    calc
      (H * (2 * ε)⁻¹) ^ 2 ≤ ((2 : ℝ) ^ wH * (2 : ℝ) ^ wEps) ^ 2 := by gcongr
      _ = (2 : ℝ) ^ (2 * wH + 2 * wEps) := by rw [← pow_add, ← pow_mul]; ring_nf
      _ ≤ (2 : ℝ) ^ M := two_pow_real_mono (by dsimp [M]; omega)
  have hsum : ((cutoffN D H ρ ε + D : ℕ) : ℝ) ≤
      (2 : ℝ) ^ polyaSpecializedBitWidth wD wH wRho wEps := by
    push_cast
    have h5 : 5 * (2 : ℝ) ^ M ≤ 8 * (2 : ℝ) ^ M := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ M := by positivity
      linarith
    have h8 : 8 * (2 : ℝ) ^ M = (2 : ℝ) ^ polyaSpecializedBitWidth wD wH wRho wEps := by
      change 8 * (2 : ℝ) ^ M = (2 : ℝ) ^ (M + 3)
      rw [pow_add]; ring
    linarith
  exact_mod_cast hsum

/-- Specialized exponential bit-width bound for `cutoffN` at `ε = objective D b (1/2) / 2`. -/
theorem cutoffN_objective_le_two_pow {D wD wH wRho wObj : ℕ}
    {b : ℕ → ℝ → ℝ} {H ρ : ℝ}
    (hH0 : 0 ≤ H) (hρ0 : 0 < ρ) (hobj0 : 0 < objective D b (1 / 2))
    (hD : D ≤ 2 ^ wD) (hH : H ≤ (2 : ℝ) ^ wH)
    (hρ : (2 : ℝ) ^ (-(wRho : ℤ)) ≤ ρ)
    (hobj : (2 : ℝ) ^ (-(wObj : ℤ)) ≤ objective D b (1 / 2)) :
    cutoffN D H ρ (objective D b (1 / 2) / 2) + D ≤
      2 ^ polyaSpecializedBitWidth wD wH wRho wObj := by
  have hε : (2 : ℝ) ^ (-(wObj : ℤ)) ≤ 2 * (objective D b (1 / 2) / 2) := by
    simpa [mul_div_cancel₀] using hobj
  exact cutoffN_add_le_two_pow hH0 hρ0 (half_pos hobj0) hD hH hρ hε

/-- Quantitative positive-objective Lemma 26 with explicit linear bit-width bound on `N + D`. -/
theorem lemma26_quantitative_grid_cutoff {D wD wH wRho wDelta wObj : ℕ}
    {b : ℕ → ℝ → ℝ} {H ρ δ : ℝ}
    (g : Grid D b H ρ δ) (hρ0 : 0 < ρ) (hδ0 : 0 < δ) (hobj0 : 0 < objective D b (1 / 2))
    (hD : D ≤ 2 ^ wD) (hH : H ≤ (2 : ℝ) ^ wH)
    (hρ : (2 : ℝ) ^ (-(wRho : ℤ)) ≤ ρ) (hδ : (2 : ℝ) ^ (-(wDelta : ℤ)) ≤ δ)
    (hobj : (2 : ℝ) ^ (-(wObj : ℤ)) ≤ objective D b (1 / 2)) :
    ∃ N : ℕ,
      2 ≤ N ∧
      N + D ≤ 2 ^ polyaBitWidth wD wH wRho wDelta wObj ∧
      (∀ l, 0 ≤ (average N D b).coeff l) ∧
      average N D b ≠ 0 ∧
      (average N D b).coeff 0 = b 0 0 ∧
      (average N D b).support ⊆ range (N + D + 1) ∧
      (2 : ℝ) ^ (N + D - 1) * objective D b (1 / 2) < (average N D b).eval 1 ∧
      0 < (average N D b).eval 1 := by
  let N := cutoffN_general D H ρ δ (objective D b (1 / 2) / 2)
  have hdeg := cutoffN_general_objective_le_two_pow g.control.nonneg hρ0 hδ0 hobj0 hD hH hρ hδ hobj
  obtain ⟨hc, hnz, h0, hsupp, hlow, hpos⟩ :=
    lemma26_positive_objective_from g hρ0 hδ0 hobj0 (le_refl N)
  exact ⟨N, le_max_left _ _, hdeg, hc, hnz, h0, hsupp, hlow, hpos⟩

/-- Specialized quantitative positive-objective Lemma 26 (`δ = H⁻¹`) with explicit linear
bit-width bound on `N + D`. -/
theorem lemma26_quantitative_grid_cutoff_specialized {D wD wH wRho wObj : ℕ}
    {b : ℕ → ℝ → ℝ} {H ρ : ℝ}
    (g : Grid D b H ρ H⁻¹) (hH0 : 0 < H) (hρ0 : 0 < ρ) (hobj0 : 0 < objective D b (1 / 2))
    (hD : D ≤ 2 ^ wD) (hH : H ≤ (2 : ℝ) ^ wH)
    (hρ : (2 : ℝ) ^ (-(wRho : ℤ)) ≤ ρ)
    (hobj : (2 : ℝ) ^ (-(wObj : ℤ)) ≤ objective D b (1 / 2)) :
    ∃ N : ℕ,
      2 ≤ N ∧
      N + D ≤ 2 ^ polyaSpecializedBitWidth wD wH wRho wObj ∧
      (∀ l, 0 ≤ (average N D b).coeff l) ∧
      average N D b ≠ 0 ∧
      (average N D b).coeff 0 = b 0 0 ∧
      (average N D b).support ⊆ range (N + D + 1) ∧
      (2 : ℝ) ^ (N + D - 1) * objective D b (1 / 2) < (average N D b).eval 1 ∧
      0 < (average N D b).eval 1 := by
  let N := cutoffN D H ρ (objective D b (1 / 2) / 2)
  have hdeg := cutoffN_objective_le_two_pow hH0.le hρ0 hobj0 hD hH hρ hobj
  obtain ⟨hc, hnz, h0, hsupp, herr⟩ :=
    lemma26_assembled_specialized g hH0 hρ0 (half_pos hobj0) (le_refl N)
  have h2 : 2 ≤ N := le_max_left _ _
  have hlow : objective D b (1 / 2) / 2 < (average N D b).eval 1 / 2 ^ (N + D) := by
    linarith [(abs_lt.mp herr).1]
  have hmul : (2 : ℝ) ^ (N + D) * (objective D b (1 / 2) / 2) < (average N D b).eval 1 := by
    rwa [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (N + D)), mul_comm] at hlow
  have hpow : (2 : ℝ) ^ (N + D) * (objective D b (1 / 2) / 2) =
      (2 : ℝ) ^ (N + D - 1) * objective D b (1 / 2) := by
    have hnd : N + D = (N + D - 1) + 1 := by omega
    conv_lhs => rw [hnd, pow_succ]
    ring
  rw [hpow] at hmul
  exact ⟨N, h2, hdeg, hc, hnz, h0, hsupp, hmul, lt_trans (by positivity) hmul⟩

end PolyaBitWidth

section EndpointRadiusBridge

/-- Bit-width bounding the inverse endpoint sign-stability radius at both `0` and `1`
from `UniformComplete.lemma25_complete` in dimension `n`, coefficient bit-width `b`,
and column count `s`. -/
def lemma25EndpointRadiusBits (n b s : ℕ) : ℕ :=
  let D_phi := Program.boundDegree (n + 1) (2 * n)
  let T := lemma25Constant0 n + lemma25Constant1 n * (b + s.log2)
  2 * ((4 * D_phi + 1).log2 + 1) + T + 4 * D_phi + 2

theorem lemma25EndpointRadiusBits_linear (n : ℕ) :
    ∃ α β : ℕ, ∀ b s : ℕ,
      lemma25EndpointRadiusBits n b s ≤ α * (b + s.log2) + β := by
  refine ⟨lemma25Constant1 n,
    2 * ((4 * Program.boundDegree (n + 1) (2 * n) + 1).log2 + 1) + lemma25Constant0 n +
      4 * Program.boundDegree (n + 1) (2 * n) + 2, fun b s => ?_⟩
  dsimp only [lemma25EndpointRadiusBits]
  omega

private noncomputable def normalizedBits11Poly : Polynomial ℕ :=
  let detN2 := (Polynomial.X + (Polynomial.C 2 + Polynomial.C 1 + Polynomial.C 4)) * Polynomial.X
  let raw11 := (Polynomial.X + (Polynomial.C 2 + (Polynomial.X + (Polynomial.C 2 + detN2)))) +
    Polynomial.C 1
  let samp2n := Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + (raw11 + Polynomial.C 1) +
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X)
  let fac2n := (Polynomial.C 4 * Polynomial.X + Polynomial.C 1 + samp2n + Polynomial.C 3) *
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 2)
  Polynomial.C 1 + fac2n

private noncomputable def boundDegreePoly : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X + (Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X)

private noncomputable def lemma25C0Poly : Polynomial ℕ :=
  let d := boundDegreePoly
  let b := normalizedBits11Poly + Polynomial.C 1
  let detR := (Polynomial.X + Polynomial.C 1 + (Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + b)) *
    (Polynomial.X + Polynomial.C 1)
  let r := Polynomial.X + Polynomial.C 1 + Polynomial.C 1 + (Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + b + detR)
  Polynomial.C 5 * d + Polynomial.C 4 + Polynomial.C 4 * r

private noncomputable def lemma25C1Poly : Polynomial ℕ :=
  Polynomial.C 4 * (Polynomial.X + Polynomial.C 2) *
    (Polynomial.C 1 + (Polynomial.C 3 * Polynomial.X + Polynomial.C 2) *
      (Polynomial.C 4 * Polynomial.X + Polynomial.C 2))

/-- Explicit `Polynomial ℕ` bounding `lemma25Constant0 n + lemma25Constant1 n * (b + ℓ)`
in `n + b + ℓ`. -/
noncomputable def lemma25TestBitsPoly : Polynomial ℕ :=
  lemma25C0Poly + lemma25C1Poly * Polynomial.X

/-- Explicit `Polynomial ℕ` bounding `lemma25EndpointRadiusBits n b s` in `n + b + s.log2`. -/
noncomputable def lemma25EndpointRadiusPoly : Polynomial ℕ :=
  Polynomial.C 2 * (Polynomial.C 4 * boundDegreePoly + Polynomial.C 2) +
    lemma25TestBitsPoly + Polynomial.C 4 * boundDegreePoly + Polynomial.C 2

theorem lemma25Constant0_le_poly (n : ℕ) :
    lemma25Constant0 n ≤ lemma25C0Poly.eval n := by
  unfold lemma25Constant0 testBits productBits rowBits detBits
    normalizedBits factorBits sampleBits rawBits detBits gramBits Program.boundDegree
    lemma25C0Poly boundDegreePoly normalizedBits11Poly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  apply le_of_eq
  ring

theorem lemma25Constant1_le_poly (n : ℕ) :
    lemma25Constant1 n ≤ lemma25C1Poly.eval n := by
  unfold lemma25Constant1 lemma25C1Poly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  nlinarith

theorem lemma25TestBound_le_poly (n b ℓ : ℕ) :
    lemma25Constant0 n + lemma25Constant1 n * (b + ℓ) ≤
      lemma25TestBitsPoly.eval (n + b + ℓ) := by
  have h0 := (lemma25Constant0_le_poly n).trans
    (monotone_eval_nat lemma25C0Poly (by omega : n ≤ n + b + ℓ))
  have h1 := (lemma25Constant1_le_poly n).trans
    (monotone_eval_nat lemma25C1Poly (by omega : n ≤ n + b + ℓ))
  have hbl : b + ℓ ≤ n + b + ℓ := by omega
  simp only [lemma25TestBitsPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  nlinarith

theorem lemma25EndpointRadiusBits_le_poly (n b s : ℕ) :
    lemma25EndpointRadiusBits n b s ≤ lemma25EndpointRadiusPoly.eval (n + b + s.log2) := by
  have hD : Program.boundDegree (n + 1) (2 * n) ≤ boundDegreePoly.eval (n + b + s.log2) := by
    have h1 : Program.boundDegree (n + 1) (2 * n) = boundDegreePoly.eval n := by
      unfold Program.boundDegree boundDegreePoly
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [h1]
    exact monotone_eval_nat boundDegreePoly (by omega)
  have hlog : (4 * Program.boundDegree (n + 1) (2 * n) + 1).log2 + 1 ≤
      4 * Program.boundDegree (n + 1) (2 * n) + 2 := by
    have hle : (4 * Program.boundDegree (n + 1) (2 * n) + 1).log2 ≤
        4 * Program.boundDegree (n + 1) (2 * n) + 1 :=
      log2_le_of_le_two_pow Nat.lt_two_pow_self.le
    omega
  have hT := lemma25TestBound_le_poly n b s.log2
  unfold lemma25EndpointRadiusBits lemma25EndpointRadiusPoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  omega

/-- The inverse endpoint stability radius from `UniformComplete.lemma25_complete` is
bounded by `2 ^ lemma25EndpointRadiusBits n b s`. -/
theorem lemma25_endpoint_radius_le_two_pow {r n b s : ℕ} (hr : r ≤ n) :
    let m := normalizedBits r (b + 1) (s.log2 + 1)
    let D_phi := Program.boundDegree (r + 1) (2 * r)
    let B_phi := rowBits (r + 1) (2 * r) (m + b)
    let H_t := 2 ^ testBits D_phi B_phi
    let H₁ := (4 * D_phi + 1) * H_t * 2 ^ (4 * D_phi)
    (2 * (4 * D_phi + 1) * H₁ : ℝ) ≤ (2 : ℝ) ^ lemma25EndpointRadiusBits n b s ∧
    (2 : ℝ) ^ (-(lemma25EndpointRadiusBits n b s : ℤ)) ≤ (2 * (4 * D_phi + 1) * H₁ : ℝ)⁻¹ := by
  intro m D_phi B_phi H_t H₁
  have hD_le : D_phi ≤ Program.boundDegree (n + 1) (2 * n) := by
    unfold D_phi Program.boundDegree
    gcongr
  have hT_le : testBits D_phi B_phi ≤ lemma25Constant0 n + lemma25Constant1 n * (b + s.log2) :=
    phi_testBits_le_fixed hr
  have h4D_lt : 4 * D_phi + 1 < 2 ^ ((4 * Program.boundDegree (n + 1) (2 * n) + 1).log2 + 1) :=
    Nat.lt_of_le_of_lt (by omega) (lt_two_pow_log2_succ (4 * Program.boundDegree (n + 1) (2 * n) + 1))
  have hnat : 2 * (4 * D_phi + 1) * H₁ ≤ 2 ^ lemma25EndpointRadiusBits n b s := by
    let L := (4 * Program.boundDegree (n + 1) (2 * n) + 1).log2 + 1
    let T := lemma25Constant0 n + lemma25Constant1 n * (b + s.log2)
    have h4D_le : 4 * D_phi + 1 ≤ 2 ^ L := h4D_lt.le
    have hHt_le : H_t ≤ 2 ^ T := Nat.pow_le_pow_right (by decide) hT_le
    have h4Dexp_le : 2 ^ (4 * D_phi) ≤ 2 ^ (4 * Program.boundDegree (n + 1) (2 * n)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    calc
      2 * (4 * D_phi + 1) * ((4 * D_phi + 1) * H_t * 2 ^ (4 * D_phi))
          ≤ 2 * 2 ^ L * (2 ^ L * 2 ^ T * 2 ^ (4 * Program.boundDegree (n + 1) (2 * n))) := by
            gcongr
      _ = 2 ^ (1 + L + (L + T + 4 * Program.boundDegree (n + 1) (2 * n))) := by
            rw [pow_add, pow_add, pow_add, pow_add, pow_one]; ring
      _ ≤ 2 ^ lemma25EndpointRadiusBits n b s := by
            refine Nat.pow_le_pow_right (by decide) ?_
            dsimp [lemma25EndpointRadiusBits, L, T]
            omega
  have hreal : (2 * (4 * D_phi + 1) * H₁ : ℝ) ≤ (2 : ℝ) ^ lemma25EndpointRadiusBits n b s := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (2 * (4 * D_phi + 1) * H₁ : ℝ) := by
    have hH1 : 0 < H₁ := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))
      (Nat.pow_pos (by decide))
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hH1
  refine ⟨hreal, ?_⟩
  rw [zpow_neg, zpow_natCast]
  exact inv_anti₀ hpos hreal

end EndpointRadiusBridge

section VectorBernsteinBridge

/-- The Bernstein-basis `t`-polynomial encoded by a coefficient vector `f : ℕ → ℝ`
of degree `D`: `∑ l ∈ range (D + 1), C (D.choose l * f l) * X^l * (1 - X)^(D - l)`. -/
noncomputable def bernPoly (D : ℕ) (f : ℕ → ℝ) : ℝ[X] :=
  ∑ l ∈ range (D + 1), C ((D.choose l : ℝ) * f l) * X ^ l * (1 - X) ^ (D - l)

/-- Under the odds substitution `z = t / (1 - t)` (`t = z / (1 + z)`),
`Averaging.sample D b u` equals `(1 + z)^D * (bernPoly D (fun l => b l u)).eval (z / (1 + z))`. -/
theorem sample_eval_eq_bernPoly_eval (D : ℕ) (b : ℕ → ℝ → ℝ) (u : ℝ) {z : ℝ}
    (hz : 1 + z ≠ 0) :
    (sample D b u).eval z =
      (1 + z) ^ D * (bernPoly D (fun l => b l u)).eval (z / (1 + z)) := by
  simp only [sample, encode, bernPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    eval_sub, eval_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl_le : l ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have h1z : 1 - z / (1 + z) = 1 / (1 + z) := by
    field_simp [hz]
    ring
  rw [h1z, div_pow, div_pow, one_pow]
  have hpow : (1 + z) ^ D = (1 + z) ^ l * (1 + z) ^ (D - l) := by
    rw [← pow_add, Nat.add_sub_of_le hl_le]
  calc
    (D.choose l : ℝ) * b l u * z ^ l
        = (1 + z) ^ l * (1 + z) ^ (D - l) *
            ((D.choose l : ℝ) * b l u * (z ^ l / (1 + z) ^ l) * (1 / (1 + z) ^ (D - l))) := by
          field_simp [hz]
    _ = (1 + z) ^ D *
          ((D.choose l : ℝ) * b l u * (z ^ l / (1 + z) ^ l) * (1 / (1 + z) ^ (D - l))) := by
          rw [← hpow]

/-- If `u ↦ bernPoly D (fun l => b i l u)` lies in the kernel of `pencil A B`,
then `i ↦ sample D (b i) u` lies in the kernel of the odds pencil `C (A i k) + X * C (B i k)`. -/
theorem sample_kernel_of_bernPoly_kernel {s n D : ℕ} {A B : Fin s → Fin n → ℝ}
    {b : Fin s → ℕ → ℝ → ℝ} {u : ℝ}
    (hsol : Saturated.pencil A B *ᵥ (fun i => bernPoly D (fun l => b i l u)) = 0) :
    ∀ k : Fin n,
      (∑ i : Fin s, (C (A i k) + X * C (B i k)) * sample D (b i) u) = 0 := by
  intro k
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).mono
  intro z hz
  have h1z : (1 : ℝ) + z ≠ 0 := (add_pos one_pos hz.1).ne'
  have hrow (a c : ℝ) : a + z * c = (1 + z) * ((1 - z / (1 + z)) * a + z / (1 + z) * c) := by
    field_simp [h1z]
    ring
  have heq := congrArg (Polynomial.eval (z / (1 + z))) (congrFun hsol k)
  simp only [Saturated.pencil, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
    eval_finsetSum, eval_mul, eval_add, eval_sub, eval_one, eval_C, eval_X,
    eval_zero] at heq ⊢
  refine Eq.trans ?_ ((congrArg (fun t => ((1 + z) * (1 + z) ^ D) * t) heq).trans (mul_zero _))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hrow (A i k) (B i k), sample_eval_eq_bernPoly_eval D (b i) u h1z]
  ring

/-- Componentwise Bernstein averaging preserves the odds-pencil kernel equation
whenever the sampled polynomial vectors at all mesh points `node N j` (`j ≤ N`)
satisfy the odds-pencil kernel equation. -/
theorem average_kernel_of_sample_kernel {s n N D : ℕ} {A B : Fin s → Fin n → ℝ}
    {b : Fin s → ℕ → ℝ → ℝ}
    (hker : ∀ j ≤ N, ∀ k : Fin n,
      (∑ i : Fin s, (C (A i k) + X * C (B i k)) * sample D (b i) (node N j)) = 0) :
    ∀ k : Fin n,
      (∑ i : Fin s, (C (A i k) + X * C (B i k)) * average N D (b i)) = 0 := by
  intro k
  simp only [average, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hterm : ∀ i : Fin s,
      (C (A i k) + X * C (B i k)) * (C (N.choose j : ℝ) * X ^ j * sample D (b i) (node N j)) =
        (C (N.choose j : ℝ) * X ^ j) *
          ((C (A i k) + X * C (B i k)) * sample D (b i) (node N j)) := fun i => by ring
  simp_rw [hterm, ← Finset.mul_sum, hker j hj_le k, mul_zero]

/-- Quantitative real vector Bernstein averaging → `Dual.PolyKernel` bridge. -/
theorem vector_bernstein_polyKernel_real {s n D N : ℕ} {A B : Fin s → Fin n → ℝ}
    {b : Fin s → ℕ → ℝ → ℝ} {H ρ δ ε : ℝ}
    (g : ∀ i, Grid D (b i) H ρ δ)
    (hker : ∀ j ≤ N, Saturated.pencil A B *ᵥ (fun i => bernPoly D (fun l => b i l (node N j))) = 0)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hε : 0 < ε) (hN : cutoffN_general D H ρ δ ε ≤ N) :
    let Y : Fin s → ℝ[X] := fun i => average N D (b i)
    Dual.PolyKernel A B (N + D) Y ∧
    (∀ i, Y i ≠ 0) ∧
    (∀ i, (Y i).coeff 0 = b i 0 0) ∧
    (∀ i, |(Y i).eval 1 / 2 ^ (N + D) - objective D (b i) (1 / 2)| < ε) := by
  intro Y
  have havg := fun i => lemma26_assembled (g i) hρ hδ hε hN
  have hpoly : Dual.PolyKernel A B (N + D) Y := by
    refine ⟨fun i => (havg i).2.2.2.1, fun i l => (havg i).1 l, ?_⟩
    exact average_kernel_of_sample_kernel fun j hj =>
      sample_kernel_of_bernPoly_kernel (hker j hj)
  exact ⟨hpoly, fun i => (havg i).2.1, fun i => (havg i).2.2.1, fun i => (havg i).2.2.2.2⟩

private theorem weighted_eval_one_pos {s M : ℕ} {Y : Fin s → ℝ[X]}
    {obj c : Fin s → ℝ} {ε : ℝ}
    (herr : ∀ i, |(Y i).eval 1 / 2 ^ M - obj i| < ε)
    (hbd : ε * ∑ i : Fin s, |c i| ≤ (∑ i : Fin s, obj i * c i) / 2)
    (hpos : 0 < ∑ i : Fin s, obj i * c i) :
    0 < ∑ i : Fin s, Dual.atOne (Y i) * c i := by
  have hatOne (i : Fin s) : Dual.atOne (Y i) = (Y i).eval 1 := by
    rw [Polynomial.eval_eq_sum]
    simp [Dual.atOne]
  have hrew : (∑ i : Fin s, (Y i).eval 1 * c i) / 2 ^ M - ∑ i : Fin s, obj i * c i =
      ∑ i : Fin s, ((Y i).eval 1 / 2 ^ M - obj i) * c i := by
    rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hdiff_bound :
      |(∑ i : Fin s, (Y i).eval 1 * c i) / 2 ^ M - ∑ i : Fin s, obj i * c i| ≤
        (∑ i : Fin s, obj i * c i) / 2 := by
    rw [hrew]
    calc
      |∑ i : Fin s, ((Y i).eval 1 / 2 ^ M - obj i) * c i|
          ≤ ∑ i : Fin s, |((Y i).eval 1 / 2 ^ M - obj i) * c i| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin s, ε * |c i| := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (herr i).le (abs_nonneg _)
      _ = ε * ∑ i : Fin s, |c i| := (Finset.mul_sum ..).symm
      _ ≤ (∑ i : Fin s, obj i * c i) / 2 := hbd
  have hlow : 0 < (∑ i : Fin s, (Y i).eval 1 * c i) / 2 ^ M := by
    linarith [(abs_le.mp hdiff_bound).1]
  have hmul : 0 < ∑ i : Fin s, (Y i).eval 1 * c i := by
    by_contra! hle
    have hdiv : (∑ i : Fin s, (Y i).eval 1 * c i) / 2 ^ M ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hle (by positivity)
    linarith
  simpa only [hatOne] using hmul

/-- Quantitative rational vector Bernstein averaging → `Dual.PolyKernel` bridge via
`BernsteinRat.rat_poly`, with explicit `2 ^ polyaBitWidth` degree bound. -/
theorem vector_bernstein_polyKernel_rat {s n D wD wH wRho wDelta wEps : ℕ}
    {A B : Fin s → Fin n → ℚ} {c : Fin s → ℚ} {ranking : Bool}
    {b : Fin s → ℕ → ℝ → ℝ} {H ρ δ ε : ℝ}
    (g : ∀ i, Grid D (b i) H ρ δ)
    (hker : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      Saturated.pencil (fun i j => (A i j : ℝ)) (fun i j => (B i j : ℝ)) *ᵥ
        (fun i => bernPoly D (fun l => b i l u)) = 0)
    (hρ0 : 0 < ρ) (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hD : D ≤ 2 ^ wD) (hH : H ≤ (2 : ℝ) ^ wH)
    (hρ : (2 : ℝ) ^ (-(wRho : ℤ)) ≤ ρ) (hδ : (2 : ℝ) ^ (-(wDelta : ℤ)) ≤ δ)
    (hε : (2 : ℝ) ^ (-(wEps : ℤ)) ≤ 2 * ε)
    (hobj : if ranking then 0 < ∑ i : Fin s, b i 0 0 * (c i : ℝ)
      else ε * (∑ i : Fin s, |(c i : ℝ)|) ≤ (∑ i : Fin s, objective D (b i) (1 / 2) * (c i : ℝ)) / 2 ∧
        0 < ∑ i : Fin s, objective D (b i) (1 / 2) * (c i : ℝ)) :
    ∃ (d : ℕ) (Z : Fin s → ℚ[X]),
      d ≤ 2 ^ polyaBitWidth wD wH wRho wDelta wEps ∧
      Dual.PolyKernel A B d Z ∧
      (∀ i, Z i ≠ 0) ∧
      0 < ∑ i, (if ranking then (Z i).coeff 0 else Dual.atOne (Z i)) * c i := by
  let N := cutoffN_general D H ρ δ ε
  have hNpos : 0 < N := lt_of_lt_of_le (by decide) (le_max_left _ _)
  have hnode : ∀ j ≤ N, node N j ∈ Set.Icc (0 : ℝ) 1 := fun j hj => by
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    exact ⟨div_nonneg (Nat.cast_nonneg _) hNp.le,
      (div_le_one hNp).mpr (Nat.cast_le.mpr hj)⟩
  have hH0 : 0 ≤ H := by
    by_cases hs : 0 < s
    · let i₀ : Fin s := ⟨0, hs⟩
      exact (g i₀).control.nonneg
    · have hs0 : s = 0 := Nat.eq_zero_of_not_pos hs
      subst hs0
      cases ranking <;> simp at hobj
  have hdeg : N + D ≤ 2 ^ polyaBitWidth wD wH wRho wDelta wEps :=
    cutoffN_general_add_le_two_pow hH0 hρ0 hδ0 hε0 hD hH hρ hδ hε
  obtain ⟨hpolyR, hsuppR, h0R, herrR⟩ := vector_bernstein_polyKernel_real g
    (fun j hj => hker (node N j) (hnode j hj)) hρ0 hδ0 hε0 (le_refl N)
  let Y : Fin s → ℝ[X] := fun i => average N D (b i)
  have hobjR : 0 < ∑ i : Fin s, (if ranking then (Y i).coeff 0 else Dual.atOne (Y i)) * (c i : ℝ) := by
    cases ranking with
    | true =>
      simp only [↓reduceIte] at hobj ⊢
      have h0R' : ∀ i : Fin s, (Y i).coeff 0 = b i 0 0 := h0R
      simp_rw [h0R']
      exact hobj
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hobj ⊢
      exact weighted_eval_one_pos herrR hobj.1 hobj.2
  obtain ⟨Z, hkerZ, hsuppZ, hobjZ⟩ := rat_poly ranking hpolyR hsuppR hobjR
  exact ⟨N + D, Z, hdeg, hkerZ, hsuppZ, hobjZ⟩

/-- Discharge of `IntegerLift.Degree24` from a quantitative local Bernstein-grid hypothesis
witnessing `Grid` families with bit-width bounded by `degree`. -/
theorem degree24_of_quantitative_grid {r n bits degree : ℕ}
    {A B : Fin r → Fin n → ℚ}
    (hgrid : ∀ {s : ℕ} (p : Fin s → Fin r), Support A B p →
      ∀ R, Projected A B p R → Saturated.Interior R →
      ∀ c : Fin s → ℤ, (∀ j, (c j).natAbs ≤ 2 ^ bits) →
      0 < phi R (fun j => (c j : ℝ)) (1 / 2) →
      ∃ (D wD wH wRho wDelta wEps : ℕ) (b : Fin s → ℕ → ℝ → ℝ) (H ρ δ ε : ℝ),
        polyaBitWidth wD wH wRho wDelta wEps ≤ degree ∧
        (∀ i, Grid D (b i) H ρ δ) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1,
          Saturated.pencil (fun i j => (A (p i) j : ℝ)) (fun i j => (B (p i) j : ℝ)) *ᵥ
            (fun i => bernPoly D (fun l => b i l u)) = 0) ∧
        0 < ρ ∧ 0 < δ ∧ 0 < ε ∧
        D ≤ 2 ^ wD ∧ H ≤ (2 : ℝ) ^ wH ∧
        (2 : ℝ) ^ (-(wRho : ℤ)) ≤ ρ ∧ (2 : ℝ) ^ (-(wDelta : ℤ)) ≤ δ ∧
        (2 : ℝ) ^ (-(wEps : ℤ)) ≤ 2 * ε ∧
        ε * (∑ i : Fin s, |((c i : ℚ) : ℝ)|) ≤
          (∑ i : Fin s, objective D (b i) (1 / 2) * ((c i : ℚ) : ℝ)) / 2 ∧
        0 < ∑ i : Fin s, objective D (b i) (1 / 2) * ((c i : ℚ) : ℝ)) :
    Degree24 A B bits degree := by
  intro s p hs R hproj hint c hc hpos
  obtain ⟨D, wD, wH, wRho, wDelta, wEps, b, H, ρ, δ, ε,
    hdeg, g, hker, hρ0, hδ0, hε0, hD, hH, hρ, hδ, hε, hbd, hobj⟩ :=
    hgrid p hs R hproj hint c hc hpos
  obtain ⟨d, Z, hd, hkerZ, _, hobjZ⟩ :=
    vector_bernstein_polyKernel_rat (c := fun j => (c j : ℚ)) (ranking := false)
      g hker hρ0 hδ0 hε0 hD hH hρ hδ hε ⟨hbd, hobj⟩
  exact ⟨d, hd.trans (Nat.pow_le_pow_right (by decide) hdeg), Z, hkerZ, hobjZ⟩

end VectorBernsteinBridge

/-! ## 2. Bounded Deletion-Trace Certificates & LP Test Polynomial Bounds (Theorem 27) -/

section DeletionTraces

/-- Terminal branch kind of a Theorem 27 support-elimination trace. -/
inductive TraceEnd
  | full
  | reject
  | accept
  deriving DecidableEq

/-- Concrete finite deletion trace matching `Saturated.Run` on `s` initial rows. -/
inductive DeletionTrace : ℕ → Type
  | stop {s : ℕ} (kind : TraceEnd) : DeletionTrace s
  | erase {s : ℕ} (i : Fin (s + 1)) (next : DeletionTrace s) : DeletionTrace (s + 1)

namespace DeletionTrace

/-- Number of deletion steps in a `DeletionTrace`. -/
def length : {s : ℕ} → DeletionTrace s → ℕ
  | _, .stop _ => 0
  | _, .erase _ next => next.length + 1

/-- Boolean answer certified by a `DeletionTrace`. -/
def result : {s : ℕ} → DeletionTrace s → Bool
  | _, .stop .full => false
  | _, .stop .reject => false
  | _, .stop .accept => true
  | _, .erase _ next => next.result

/-- Every `DeletionTrace` on `s` rows performs at most `s` deletions. -/
theorem length_le : ∀ {s : ℕ} (t : DeletionTrace s), t.length ≤ s
  | _, .stop _ => Nat.zero_le _
  | _, .erase _ next => Nat.succ_le_succ next.length_le

/-- Extract `(endKind, deletedIndices)` from a `DeletionTrace`. -/
def toPair : {s : ℕ} → DeletionTrace s → TraceEnd × List ℕ
  | _, .stop kind => (kind, [])
  | _, .erase i next =>
    let p := next.toPair
    (p.1, i.val :: p.2)

/-- Reconstruct a `DeletionTrace s` from `(kind, indices)` if lengths and bounds match. -/
def ofPair : (s : ℕ) → TraceEnd → List ℕ → Option (DeletionTrace s)
  | _, kind, [] => some (.stop kind)
  | s + 1, kind, i :: rest =>
    if hi : i < s + 1 then
      (ofPair s kind rest).map (DeletionTrace.erase ⟨i, hi⟩)
    else none
  | 0, _, _ :: _ => none

@[simp] theorem ofPair_toPair :
    ∀ {s : ℕ} (t : DeletionTrace s), ofPair s t.toPair.1 t.toPair.2 = some t
  | s, .stop kind => by cases s <;> rfl
  | s + 1, .erase i next => by
    simp [toPair, ofPair, i.isLt, ofPair_toPair next]

theorem toPair_length_le :
    ∀ {s : ℕ} (t : DeletionTrace s), t.toPair.2.length ≤ s
  | _, .stop _ => Nat.zero_le _
  | _, .erase _ next => Nat.succ_le_succ (toPair_length_le next)

theorem mem_toPair_lt :
    ∀ {s : ℕ} (t : DeletionTrace s) {x : ℕ}, x ∈ t.toPair.2 → x < s
  | _, .stop _, _, hx => by simp [toPair] at hx
  | _, .erase i next, x, hx => by
    simp only [toPair, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact i.isLt
    · exact Nat.lt_trans (mem_toPair_lt next hmem) (Nat.lt_succ_self _)

/-- Canonical 2-bit encoding of `TraceEnd`. -/
def encodeTraceEnd : TraceEnd → Word
  | .full => [false, false]
  | .reject => [false, true]
  | .accept => [true, false]

/-- Total decoder for `encodeTraceEnd`. -/
def decodeTraceEnd : Word → Option TraceEnd
  | [false, false] => some .full
  | [false, true] => some .reject
  | [true, false] => some .accept
  | _ => none

@[simp] theorem decodeTraceEnd_encodeTraceEnd (k : TraceEnd) :
    decodeTraceEnd (encodeTraceEnd k) = some k := by
  cases k <;> rfl

/-- Canonical self-delimiting binary encoding of a `DeletionTrace s`. -/
def encode {s : ℕ} (t : DeletionTrace s) : Word :=
  let p := t.toPair
  pair (encodeTraceEnd p.1) (encodeList encodeNat p.2)

/-- Total decoder for `encode` on `s` initial rows. -/
def decode (s : ℕ) (w : Word) : Option (DeletionTrace s) :=
  match unpair w with
  | some (wk, widx) =>
    match decodeTraceEnd wk, decodeList decodeNat widx with
    | some kind, some idxs => ofPair s kind idxs
    | _, _ => none
  | none => none

@[simp] theorem decode_encode {s : ℕ} (t : DeletionTrace s) :
    decode s (encode t) = some t := by
  unfold decode encode
  simp only [unpair_pair, decodeTraceEnd_encodeTraceEnd,
    decodeList_encodeList decodeNat_encodeNat, ofPair_toPair]

/-- Explicit `Polynomial ℕ` bounding `(encode t).length` in `s` (and `w.length`). -/
noncomputable def theorem27TraceBitsPoly : Polynomial ℕ :=
  Polynomial.X * (Polynomial.C 2 * (Polynomial.X + Polynomial.C 1) + Polynomial.C 2) +
    Polynomial.C 6

theorem length_encode_le {s : ℕ} (t : DeletionTrace s) :
    (encode t).length ≤ theorem27TraceBitsPoly.eval s := by
  have hmem : ∀ x ∈ t.toPair.2, (encodeNat x).length ≤ s + 1 := fun x hx =>
    length_encodeNat_le_of_le ((mem_toPair_lt t hx).le.trans Nat.lt_two_pow_self.le)
  have hlist := length_encodeList_le hmem
  have hlen := toPair_length_le t
  have hmul : t.toPair.2.length * (2 * (s + 1) + 2) ≤ s * (2 * (s + 1) + 2) :=
    Nat.mul_le_mul_right _ hlen
  have hend : (encodeTraceEnd t.toPair.1).length = 2 := by
    cases t.toPair.1 <;> rfl
  simp only [encode, length_pair, hend, theorem27TraceBitsPoly, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- Semantic validity predicate tying a concrete `DeletionTrace s` to `Saturated.Run`. -/
inductive Valid {F : Type} [Field F] [LinearOrder F] (e : F →+* ℝ) (n : ℕ) (ranking : Bool) :
    {s : ℕ} → (Fin s → Fin n → F) → (Fin s → Fin n → F) → (Fin s → F) →
    DeletionTrace s → Prop
  | full {s : ℕ} {A B : Fin s → Fin n → F} {c : Fin s → F}
      (bad : s ≤ genericRank (Saturated.pencil A B)) : Valid e n ranking A B c (.stop .full)
  | reject {s : ℕ} {A B : Fin s → Fin n → F} {c : Fin s → F}
      (P : Projector e A B) (miss : ¬ Objective P.R (e ∘ c) ranking) :
      Valid e n ranking A B c (.stop .reject)
  | accept {s : ℕ} {A B : Fin s → Fin n → F} {c : Fin s → F}
      (P : Projector e A B) (ok : Conditions P.R (e ∘ c) ranking) :
      Valid e n ranking A B c (.stop .accept)
  | erase {s : ℕ} {A B : Fin (s + 1) → Fin n → F} {c : Fin (s + 1) → F}
      (P : Projector e A B) (i : Fin (s + 1)) (step : P.CanDelete i)
      {next : DeletionTrace s}
      (hnext : Valid e n ranking (A ∘ i.succAbove) (B ∘ i.succAbove) (c ∘ i.succAbove) next) :
      Valid e n ranking A B c (.erase i next)

theorem Valid.toRun {F : Type} [Field F] [LinearOrder F] {e : F →+* ℝ} {n : ℕ}
    {ranking : Bool} {s : ℕ} {A B : Fin s → Fin n → F} {c : Fin s → F}
    {t : DeletionTrace s} (h : Valid e n ranking A B c t) :
    Run e n ranking A B c t.length t.result := by
  induction h with
  | full bad => exact .full bad
  | reject P miss => exact .reject P miss
  | accept P ok => exact .accept P ok
  | erase P i step _ ih => exact .erase P i step ih

theorem exists_of_run {F : Type} [Field F] [LinearOrder F] {e : F →+* ℝ} {n : ℕ}
    {ranking : Bool} {s k : ℕ} {A B : Fin s → Fin n → F} {c : Fin s → F}
    {res : Bool} (run : Run e n ranking A B c k res) :
    ∃ t : DeletionTrace s, Valid e n ranking A B c t ∧ t.length = k ∧ t.result = res := by
  induction run with
  | full bad => exact ⟨.stop .full, .full bad, rfl, rfl⟩
  | reject P miss => exact ⟨.stop .reject, .reject P miss, rfl, rfl⟩
  | accept P ok => exact ⟨.stop .accept, .accept P ok, rfl, rfl⟩
  | erase P i step _ ih =>
    obtain ⟨next, hvalid, hlen, hres⟩ := ih
    exact ⟨.erase i next, .erase P i step hvalid, by simp [length, hlen], hres⟩

/-- Every rational `Rows n r` has a `DeletionTrace r` whose binary serialization
is bounded by `theorem27TraceBitsPoly.eval (encodePackedRows ⟨n, r, P⟩).length`,
certifying `Test` over both `ℚ` and `ℝ`. -/
theorem theorem27_deletion_trace_rat {n r : ℕ} (P : Rows n r) (ranking : Bool) :
    ∃ t : DeletionTrace r,
      Valid (Rat.castHom ℝ) n ranking
        (if ranking then ratA P + ratB P else ratA P) (ratB P) (ratC P) t ∧
      t.length ≤ r ∧
      (encode t).length ≤ theorem27TraceBitsPoly.eval (encodePackedRows ⟨n, r, P⟩).length ∧
      (Test (ratA P) (ratB P) (ratC P) ranking ↔ t.result = true) ∧
      (Test (fun i j => (ratA P i j : ℝ)) (fun i j => (ratB P i j : ℝ))
        (fun i => (ratC P i : ℝ)) ranking ↔ t.result = true) := by
  obtain ⟨k, hk, res, run, hrat, hreal⟩ := theorem27_rat (ratA P) (ratB P) (ratC P) ranking
  obtain ⟨t, hvalid, hlen, hres⟩ := exists_of_run run
  have hconv := encodePackedRows_converse_bounds P
  have henc : (encode t).length ≤ theorem27TraceBitsPoly.eval (encodePackedRows ⟨n, r, P⟩).length :=
    (length_encode_le t).trans (monotone_eval_nat theorem27TraceBitsPoly hconv.2.1)
  subst hres
  exact ⟨t, hvalid, hlen.symm ▸ hk, henc, hrat, hreal⟩

end DeletionTrace

end DeletionTraces

section Theorem27TestPolynomials

/-- Explicit `Polynomial ℕ` bounding all `Uniform.lemma25_complete` LP block test
polynomial bit-widths on `P : Rows n r` (and any row-restriction `s' ≤ r`) in
`w.length = (encodePackedRows ⟨n, r, P⟩).length`. -/
noncomputable def theorem27TestBitsPoly : Polynomial ℕ :=
  lemma25TestBitsPoly.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 1)

/-- Explicit `Polynomial ℕ` bounding the inverse endpoint stability bit-width
from `UniformComplete.lemma25_complete` on `P : Rows n r` in `w.length`. -/
noncomputable def theorem27EndpointBitsPoly : Polynomial ℕ :=
  lemma25EndpointRadiusPoly.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 1)

/-- Explicit `Polynomial ℕ` bounding the maximum degree `4 * D_phi` of all `lemma25_complete`
test polynomials on `P : Rows n r` in `w.length`. -/
noncomputable def theorem27TestDegreePoly : Polynomial ℕ :=
  Polynomial.C 4 * boundDegreePoly

private theorem rows_int_entries_le_pow {n r : ℕ} (P : Rows n r) :
    let w := encodePackedRows ⟨n, r, P⟩
    (∀ i j, |P.A i j| ≤ (2 : ℤ) ^ w.length) ∧
    (∀ i j, |P.B i j| ≤ (2 : ℤ) ^ w.length) ∧
    (∀ i, |P.rhs i| ≤ (2 : ℤ) ^ w.length) ∧
    (∀ i j, |P.A i j + P.B i j| ≤ (2 : ℤ) ^ (w.length + 1)) := by
  have hconv := encodePackedRows_converse_bounds P
  set w := encodePackedRows ⟨n, r, P⟩
  have hA : ∀ i j, |P.A i j| ≤ (2 : ℤ) ^ w.length := fun i j => by
    have hnat : (P.A i j).natAbs ≤ 2 ^ w.length := (hconv.2.2.2.1 i).2.1 j
    rw [← Int.natCast_natAbs]
    exact_mod_cast hnat
  have hB : ∀ i j, |P.B i j| ≤ (2 : ℤ) ^ w.length := fun i j => by
    have hnat : (P.B i j).natAbs ≤ 2 ^ w.length := (hconv.2.2.2.1 i).2.2 j
    rw [← Int.natCast_natAbs]
    exact_mod_cast hnat
  have hc : ∀ i, |P.rhs i| ≤ (2 : ℤ) ^ w.length := fun i => by
    have hnat : (P.rhs i).natAbs ≤ 2 ^ w.length := (hconv.2.2.2.1 i).1
    rw [← Int.natCast_natAbs]
    exact_mod_cast hnat
  have hAB : ∀ i j, |P.A i j + P.B i j| ≤ (2 : ℤ) ^ (w.length + 1) := fun i j => by
    rw [pow_succ, mul_two]
    exact (abs_add_le _ _).trans (add_le_add (hA i j) (hB i j))
  exact ⟨hA, hB, hc, hAB⟩

private theorem log2_mono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · simp [ha]
  · have hlt : a < 2 ^ (b.log2 + 1) := h.trans_lt (lt_two_pow_log2_succ b)
    have hlog := log2_lt_of_lt_two_pow (Nat.pos_of_ne_zero ha) hlt
    omega

/-- For any `P : Rows n r` and any row-subset `ι : Fin s' → Fin r` (`s' ≤ r`) reached
during `Saturated.Run`, if `genericRank < s'`, then `Uniform.lemma25_complete` applies
with all test-polynomial degrees bounded by `theorem27TestDegreePoly.eval n` (`≤ eval w.length`),
all LP test-polynomial bit-widths bounded by `theorem27TestBitsPoly.eval w.length`,
and endpoint stability radius bounded below by `2 ^ (-theorem27EndpointBitsPoly.eval w.length)`. -/
theorem theorem27_step_lemma25_polyBounded {n r s' : ℕ} (P : Rows n r)
    (ranking : Bool) (ι : Fin s' → Fin r) (hs' : s' ≤ r)
    (lt : genericRank (Saturated.pencil (ratRows (fun j i => if ranking then P.A (ι j) i + P.B (ι j) i
      else P.A (ι j) i)) (ratRows (fun j => P.B (ι j)))) < s') :
    let w := encodePackedRows ⟨n, r, P⟩
    let A' : Fin s' → Fin n → ℤ := fun j i => if ranking then P.A (ι j) i + P.B (ι j) i else P.A (ι j) i
    let B' : Fin s' → Fin n → ℤ := fun j => P.B (ι j)
    let L := Saturated.pencil (ratRows A') (ratRows B')
    let rk := genericRank L
    let m := normalizedBits rk (w.length + 2) (s'.log2 + 1)
    let D_phi := Program.boundDegree (rk + 1) (2 * rk)
    let B_phi := rowBits (rk + 1) (2 * rk) (m + (w.length + 1))
    let B_eta := rowBits (rk + 1) (2 * rk) (s'.log2 + 1 + m)
    rk ≤ n ∧
    D_phi ≤ (n + 1) * (2 * n) + 2 * n ∧
    4 * D_phi ≤ theorem27TestDegreePoly.eval n ∧
    4 * D_phi ≤ theorem27TestDegreePoly.eval w.length ∧
    testBits D_phi B_phi ≤ theorem27TestBitsPoly.eval w.length ∧
    testBits D_phi B_eta ≤ theorem27TestBitsPoly.eval w.length ∧
    (∀ q : ℤ[X], Program.TestSize (rk + 1) (2 * rk) (m + (w.length + 1)) q →
      q.natDegree ≤ theorem27TestDegreePoly.eval w.length ∧
      ∀ k, |q.coeff k| ≤ (2 : ℤ) ^ theorem27TestBitsPoly.eval w.length) ∧
    (∀ q : ℤ[X], Program.TestSize (rk + 1) (2 * rk) (s'.log2 + 1 + m) q →
      q.natDegree ≤ theorem27TestDegreePoly.eval w.length ∧
      ∀ k, |q.coeff k| ≤ (2 : ℤ) ^ theorem27TestBitsPoly.eval w.length) ∧
    (2 : ℝ) ^ (-((theorem27EndpointBitsPoly.eval w.length : ℕ) : ℤ)) ≤
      (2 * (4 * D_phi + 1) * ((4 * D_phi + 1) * (2 ^ testBits D_phi B_phi) * 2 ^ (4 * D_phi)) : ℝ)⁻¹ := by
  intro w A' B' L rk m D_phi B_phi B_eta
  let v' : Fin s' → ℤ := fun j => P.rhs (ι j)
  have hconv := encodePackedRows_converse_bounds P
  obtain ⟨hA, hB, hc, hAB⟩ := rows_int_entries_le_pow P
  have ha' : ∀ j i, |A' j i| ≤ (2 : ℤ) ^ (w.length + 1) := fun j i => by
    dsimp [A']
    split
    · exact hAB (ι j) i
    · exact (hA (ι j) i).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
  have hb' : ∀ j i, |B' j i| ≤ (2 : ℤ) ^ (w.length + 1) := fun j i =>
    (hB (ι j) i).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
  have hv' : ∀ j, |v' j| ≤ (2 : ℤ) ^ (w.length + 1) := fun j =>
    (hc (ι j)).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
  obtain ⟨hrk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hD_n, _⟩ :=
    lemma25_complete ha' hb' hv' lt
  have hrk' : rk ≤ n := hrk
  have hD_n' : D_phi ≤ (n + 1) * (2 * n) + 2 * n := hD_n
  have hdeg_n : 4 * D_phi ≤ theorem27TestDegreePoly.eval n := by
    simp only [theorem27TestDegreePoly, boundDegreePoly, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hn_w : n ≤ w.length := hconv.1
  have hr_w : r ≤ w.length := hconv.2.1
  have hdeg_w : 4 * D_phi ≤ theorem27TestDegreePoly.eval w.length :=
    hdeg_n.trans (monotone_eval_nat theorem27TestDegreePoly hn_w)
  have hlog : s'.log2 ≤ w.length :=
    (log2_mono (hs'.trans hr_w)).trans (log2_le_of_le_two_pow Nat.lt_two_pow_self.le)
  have harg : n + (w.length + 1) + s'.log2 ≤ 3 * w.length + 1 := by omega
  have harg_eval : n + (w.length + 1) + s'.log2 ≤
      (Polynomial.C 3 * Polynomial.X + Polynomial.C 1).eval w.length := by
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using harg
  have hphi_w : testBits D_phi B_phi ≤ theorem27TestBitsPoly.eval w.length := by
    have h1 : testBits D_phi B_phi ≤ lemma25Constant0 n + lemma25Constant1 n * (w.length + 1 + s'.log2) :=
      phi_testBits_le_fixed (b := w.length + 1) (s := s') hrk'
    have h2 : lemma25Constant0 n + lemma25Constant1 n * (w.length + 1 + s'.log2) ≤
        lemma25TestBitsPoly.eval (n + (w.length + 1) + s'.log2) :=
      lemma25TestBound_le_poly n (w.length + 1) s'.log2
    rw [theorem27TestBitsPoly, Polynomial.eval_comp]
    exact (h1.trans h2).trans (monotone_eval_nat lemma25TestBitsPoly harg_eval)
  have heta_w : testBits D_phi B_eta ≤ theorem27TestBitsPoly.eval w.length := by
    have h1 : testBits D_phi B_eta ≤ lemma25Constant0 n + lemma25Constant1 n * (w.length + 1 + s'.log2) :=
      eta_testBits_le_fixed (b := w.length + 1) (s := s') hrk'
    have h2 : lemma25Constant0 n + lemma25Constant1 n * (w.length + 1 + s'.log2) ≤
        lemma25TestBitsPoly.eval (n + (w.length + 1) + s'.log2) :=
      lemma25TestBound_le_poly n (w.length + 1) s'.log2
    rw [theorem27TestBitsPoly, Polynomial.eval_comp]
    exact (h1.trans h2).trans (monotone_eval_nat lemma25TestBitsPoly harg_eval)
  have hq_phi : ∀ q : ℤ[X], Program.TestSize (rk + 1) (2 * rk) (m + (w.length + 1)) q →
      q.natDegree ≤ theorem27TestDegreePoly.eval w.length ∧
      ∀ k, |q.coeff k| ≤ (2 : ℤ) ^ theorem27TestBitsPoly.eval w.length := fun q hq => by
    refine ⟨hq.degree.trans hdeg_w, fun k => (hq.height k).trans ?_⟩
    exact_mod_cast Nat.pow_le_pow_right (by decide) hphi_w
  have hq_eta : ∀ q : ℤ[X], Program.TestSize (rk + 1) (2 * rk) (s'.log2 + 1 + m) q →
      q.natDegree ≤ theorem27TestDegreePoly.eval w.length ∧
      ∀ k, |q.coeff k| ≤ (2 : ℤ) ^ theorem27TestBitsPoly.eval w.length := fun q hq => by
    refine ⟨hq.degree.trans hdeg_w, fun k => (hq.height k).trans ?_⟩
    exact_mod_cast Nat.pow_le_pow_right (by decide) heta_w
  have hend : (2 : ℝ) ^ (-((theorem27EndpointBitsPoly.eval w.length : ℕ) : ℤ)) ≤
      (2 * (4 * D_phi + 1) * ((4 * D_phi + 1) * (2 ^ testBits D_phi B_phi) * 2 ^ (4 * D_phi)) : ℝ)⁻¹ := by
    have hr := (lemma25_endpoint_radius_le_two_pow (b := w.length + 1) (s := s') hrk').2
    have hpoly_ep : lemma25EndpointRadiusBits n (w.length + 1) s' ≤
        theorem27EndpointBitsPoly.eval w.length := by
      rw [theorem27EndpointBitsPoly, Polynomial.eval_comp]
      exact (lemma25EndpointRadiusBits_le_poly n (w.length + 1) s').trans
        (monotone_eval_nat lemma25EndpointRadiusPoly harg_eval)
    have hz : (2 : ℝ) ^ (-((theorem27EndpointBitsPoly.eval w.length : ℕ) : ℤ)) ≤
        (2 : ℝ) ^ (-(lemma25EndpointRadiusBits n (w.length + 1) s' : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (by positivity) (two_pow_real_mono hpoly_ep)
    dsimp only [D_phi, B_phi, m]
    push_cast at hr
    rw [show w.length + 2 = w.length + 1 + 1 by ring]
    exact hz.trans hr
  exact ⟨hrk', hD_n', hdeg_n, hdeg_w, hphi_w, heta_w, hq_phi, hq_eta, hend⟩

/-- In fixed dimension `n`, the number of LP basis blocks of order `≤ rk + 1 ≤ n + 1`
at any step `s' ≤ r` is bounded by `(n + 2) * (r + 1) ^ (2 * (n + 1))`, and across
all `≤ r` deletion steps of `Saturated.Run`, the total block count is `O_n(r^{2n+3})`. -/
theorem fixed_dim_block_count {n r s' rk : ℕ} (hs' : s' ≤ r) (hrk : rk ≤ n) :
    (∑ k ∈ range (rk + 2), Fintype.card ((Fin k → Option (Fin s')) × (Fin k → Option (Fin s')))) ≤
      (n + 2) * (r + 1) ^ (2 * (n + 1)) ∧
    (∑ k ∈ range (rk + 2), Fintype.card ((Fin k → Option (Fin s')) × (Fin k → Fin s'))) ≤
      (n + 2) * (r + 1) ^ (2 * (n + 1)) ∧
    (r + 1) * (∑ k ∈ range (rk + 2),
        Fintype.card ((Fin k → Option (Fin s')) × (Fin k → Option (Fin s')))) ≤
      (n + 2) * (r + 1) ^ (2 * n + 3) := by
  have h1 : ∀ k ∈ range (rk + 2),
      Fintype.card ((Fin k → Option (Fin s')) × (Fin k → Option (Fin s'))) ≤
        (r + 1) ^ (2 * (n + 1)) := fun k hk => by
    have hk_le : k ≤ n + 1 := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      omega
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    have hpow : (s' + 1) ^ k * (s' + 1) ^ k = (s' + 1) ^ (2 * k) := by
      rw [← pow_add, two_mul]
    rw [hpow]
    calc
      (s' + 1) ^ (2 * k) ≤ (r + 1) ^ (2 * k) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (r + 1) ^ (2 * (n + 1)) := Nat.pow_le_pow_right (Nat.succ_pos r) (by omega)
  have h2 : ∀ k ∈ range (rk + 2),
      Fintype.card ((Fin k → Option (Fin s')) × (Fin k → Fin s')) ≤
        (r + 1) ^ (2 * (n + 1)) := fun k hk => by
    have hk_le : k ≤ n + 1 := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      omega
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    have hle : (s' + 1) ^ k * s' ^ k ≤ (s' + 1) ^ k * (s' + 1) ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ s') k)
    have hpow : (s' + 1) ^ k * (s' + 1) ^ k = (s' + 1) ^ (2 * k) := by
      rw [← pow_add, two_mul]
    rw [hpow] at hle
    refine hle.trans ?_
    calc
      (s' + 1) ^ (2 * k) ≤ (r + 1) ^ (2 * k) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (r + 1) ^ (2 * (n + 1)) := Nat.pow_le_pow_right (Nat.succ_pos r) (by omega)
  have hs1 : (∑ k ∈ range (rk + 2),
      Fintype.card ((Fin k → Option (Fin s')) × (Fin k → Option (Fin s')))) ≤
      (n + 2) * (r + 1) ^ (2 * (n + 1)) := by
    calc
      _ ≤ ∑ _k ∈ range (rk + 2), (r + 1) ^ (2 * (n + 1)) := Finset.sum_le_sum h1
      _ = (rk + 2) * (r + 1) ^ (2 * (n + 1)) := by simp
      _ ≤ (n + 2) * (r + 1) ^ (2 * (n + 1)) := Nat.mul_le_mul_right _ (by omega)
  have hs2 : (∑ k ∈ range (rk + 2),
      Fintype.card ((Fin k → Option (Fin s')) × (Fin k → Fin s'))) ≤
      (n + 2) * (r + 1) ^ (2 * (n + 1)) := by
    calc
      _ ≤ ∑ _k ∈ range (rk + 2), (r + 1) ^ (2 * (n + 1)) := Finset.sum_le_sum h2
      _ = (rk + 2) * (r + 1) ^ (2 * (n + 1)) := by simp
      _ ≤ (n + 2) * (r + 1) ^ (2 * (n + 1)) := Nat.mul_le_mul_right _ (by omega)
  have hs3 : (r + 1) * (∑ k ∈ range (rk + 2),
      Fintype.card ((Fin k → Option (Fin s')) × (Fin k → Option (Fin s')))) ≤
      (n + 2) * (r + 1) ^ (2 * n + 3) := by
    calc
      (r + 1) * _ ≤ (r + 1) * ((n + 2) * (r + 1) ^ (2 * (n + 1))) :=
        Nat.mul_le_mul_left _ hs1
      _ = (n + 2) * ((r + 1) ^ (2 * (n + 1)) * (r + 1)) := by ring
      _ = (n + 2) * (r + 1) ^ (2 * n + 3) := by
        rw [← pow_succ, show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
  exact ⟨hs1, hs2, hs3⟩

/-- In fixed dimension `n`, the `phiLP` and `etaLP` test-polynomial bit-widths across
any step `s' ≤ r` of `Saturated.Run` on input height `2 ^ b` are bounded by an affine
function of `(b + r.log2)` (and hence affine in `b + r`). -/
theorem fixed_dim_testBits_affine (n : ℕ) :
    ∃ d_max α β : ℕ,
      ∀ {r s' b rk : ℕ}, s' ≤ r → rk ≤ n →
        let m := normalizedBits rk (b + 1) (s'.log2 + 1)
        let D_phi := Program.boundDegree (rk + 1) (2 * rk)
        let B_phi := rowBits (rk + 1) (2 * rk) (m + b)
        let B_eta := rowBits (rk + 1) (2 * rk) (s'.log2 + 1 + m)
        4 * D_phi ≤ d_max ∧
        testBits D_phi B_phi ≤ α * (b + r.log2) + β ∧
        testBits D_phi B_eta ≤ α * (b + r.log2) + β := by
  refine ⟨4 * Program.boundDegree (n + 1) (2 * n), lemma25Constant1 n, lemma25Constant0 n,
    fun {r s' b rk} hs' hrk => ?_⟩
  have hD : Program.boundDegree (rk + 1) (2 * rk) ≤ Program.boundDegree (n + 1) (2 * n) := by
    unfold Program.boundDegree
    gcongr
  have hlog : s'.log2 ≤ r.log2 := log2_mono hs'
  have hmul : lemma25Constant1 n * (b + s'.log2) ≤ lemma25Constant1 n * (b + r.log2) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left hlog b)
  have hphi := (phi_testBits_le_fixed (b := b) (s := s') hrk).trans (Nat.add_le_add_left hmul _)
  have heta := (eta_testBits_le_fixed (b := b) (s := s') hrk).trans (Nat.add_le_add_left hmul _)
  exact ⟨Nat.mul_le_mul_left 4 hD, by omega, by omega⟩

end Theorem27TestPolynomials

/-! ## 3. Quantitative Cutoff Package for Theorem 31, Lemma 33, and Theorem 32 -/

section Theorem31Cutoff

/-- Explicit `Polynomial ℕ` bounding all `lemma25_complete` LP test-polynomial bit-widths
on Theorem 31's extended `numbered` matrix `Q` in `(encodePackedRows ⟨n, r, P⟩).length`. -/
noncomputable def theorem31TestBitsPoly : Polynomial ℕ :=
  theorem27TestBitsPoly.comp p31Numbered

/-- Explicit `Polynomial ℕ` bounding the inverse endpoint stability bit-width on
Theorem 31's extended `numbered` matrix `Q` in `(encodePackedRows ⟨n, r, P⟩).length`. -/
noncomputable def theorem31EndpointBitsPoly : Polynomial ℕ :=
  theorem27EndpointBitsPoly.comp p31Numbered

/-- Explicit `Polynomial ℕ` bounding the serialized `DeletionTrace` length on
Theorem 31's extended `numbered` matrix `Q` in `(encodePackedRows ⟨n, r, P⟩).length`. -/
noncomputable def theorem31TraceBitsPoly : Polynomial ℕ :=
  DeletionTrace.theorem27TraceBitsPoly.comp p31Numbered

/-- Combined `PolyBounded` Theorem 31 + Lemma 25 quantitative cutoff package:
for any `P : Rows n r` and bounded generator tuple `v : Fin s → ZEdge n` (`s ≤ 2n + 1`),
the extended matrix `Q : Rows (n + s) (3 * s + r + 2)` from `theorem31_numbered_polyBounded`
has a `DeletionTrace` of length `≤ 3 * s + r + 2` and bit-length `≤ theorem31TraceBitsPoly.eval w.length`,
and at every `lemma25_complete` step on `Q` (`s' ≤ 3 * s + r + 2` rows) all LP block test
polynomials have degree `≤ (theorem27TestDegreePoly.comp p31Numbered).eval w.length` and
coefficient bit-width `≤ theorem31TestBitsPoly.eval w.length`. -/
theorem theorem31_numbered_lemma25_polyBounded {n r s : ℕ} (P : Rows n r)
    (v : Fin s → IntegerHull.ZEdge n) (hs : s ≤ 2 * n + 1)
    (hfits : ∀ i, IntegerHull.Box.Fits
      (IntegerHull.Box.edgeBits n (encodePackedRows ⟨n, r, P⟩).length
        (encodePackedRows ⟨n, r, P⟩).length) (v i)) :
    let w := encodePackedRows ⟨n, r, P⟩
    ∃ Q : Rows (n + s) (3 * s + r + 2),
      IntegerHull.Box.Height Q
        (2 ^ IntegerHull.matrixExponent n w.length w.length) ∧
      (∀ k : ℕ, IntegerHull.Depth (Separations.Over ℚ Q) k ↔
        ∃ a b, Chain.Rank (K := ℚ)
          (IntegerHull.Aux.edge P (fun i => IntegerHull.liftPair (v i)) 1) k a b) ∧
      (encodePackedRows ⟨n + s, 3 * s + r + 2, Q⟩).length ≤ p31Numbered.eval w.length ∧
      (∀ ranking : Bool, ∃ t : DeletionTrace (3 * s + r + 2),
        DeletionTrace.Valid (Rat.castHom ℝ) (n + s) ranking
          (if ranking then Decision.ratA Q + Decision.ratB Q else Decision.ratA Q)
          (Decision.ratB Q) (Decision.ratC Q) t ∧
        t.length ≤ 3 * s + r + 2 ∧
        (DeletionTrace.encode t).length ≤ theorem31TraceBitsPoly.eval w.length ∧
        (Test (Decision.ratA Q) (Decision.ratB Q) (Decision.ratC Q) ranking ↔ t.result = true)) ∧
      (∀ (ranking : Bool) {s' : ℕ} (ι : Fin s' → Fin (3 * s + r + 2)),
        s' ≤ 3 * s + r + 2 →
        genericRank (Saturated.pencil (ratRows (fun j i => if ranking then Q.A (ι j) i + Q.B (ι j) i
          else Q.A (ι j) i)) (ratRows (fun j => Q.B (ι j)))) < s' →
        let wQ := encodePackedRows ⟨n + s, 3 * s + r + 2, Q⟩
        let A' : Fin s' → Fin (n + s) → ℤ :=
          fun j i => if ranking then Q.A (ι j) i + Q.B (ι j) i else Q.A (ι j) i
        let B' : Fin s' → Fin (n + s) → ℤ := fun j => Q.B (ι j)
        let L := Saturated.pencil (ratRows A') (ratRows B')
        let rk := genericRank L
        let m := normalizedBits rk (wQ.length + 2) (s'.log2 + 1)
        let D_phi := Program.boundDegree (rk + 1) (2 * rk)
        let B_phi := rowBits (rk + 1) (2 * rk) (m + (wQ.length + 1))
        let B_eta := rowBits (rk + 1) (2 * rk) (s'.log2 + 1 + m)
        4 * D_phi ≤ theorem27TestDegreePoly.eval (3 * n + 1) ∧
        4 * D_phi ≤ (theorem27TestDegreePoly.comp p31Numbered).eval w.length ∧
        testBits D_phi B_phi ≤ theorem31TestBitsPoly.eval w.length ∧
        testBits D_phi B_eta ≤ theorem31TestBitsPoly.eval w.length ∧
        (2 : ℝ) ^ (-((theorem31EndpointBitsPoly.eval w.length : ℕ) : ℤ)) ≤
          (2 * (4 * D_phi + 1) * ((4 * D_phi + 1) * (2 ^ testBits D_phi B_phi) * 2 ^ (4 * D_phi)) : ℝ)⁻¹) := by
  intro w
  obtain ⟨Q, hQ_ht, hQ_depth, hQ_len⟩ := theorem31_numbered_polyBounded P v hs hfits
  refine ⟨Q, hQ_ht, hQ_depth, hQ_len, fun ranking => ?_, fun ranking s' ι hs' lt => ?_⟩
  · obtain ⟨t, hvalid, hlen, henc, htest, _⟩ :=
      DeletionTrace.theorem27_deletion_trace_rat Q ranking
    have henc' : (DeletionTrace.encode t).length ≤ theorem31TraceBitsPoly.eval w.length := by
      rw [theorem31TraceBitsPoly, Polynomial.eval_comp]
      exact henc.trans (monotone_eval_nat DeletionTrace.theorem27TraceBitsPoly hQ_len)
    exact ⟨t, hvalid, hlen, henc', htest⟩
  · obtain ⟨_, _, hdeg_n, hdeg_w0, hphi0, heta0, _, _, hend0⟩ :=
      theorem27_step_lemma25_polyBounded Q ranking ι hs' lt
    have hns : n + s ≤ 3 * n + 1 := by omega
    refine ⟨hdeg_n.trans (monotone_eval_nat theorem27TestDegreePoly hns), ?_, ?_, ?_, ?_⟩
    · rw [Polynomial.eval_comp]
      exact hdeg_w0.trans (monotone_eval_nat theorem27TestDegreePoly hQ_len)
    · rw [theorem31TestBitsPoly, Polynomial.eval_comp]
      exact hphi0.trans (monotone_eval_nat theorem27TestBitsPoly hQ_len)
    · rw [theorem31TestBitsPoly, Polynomial.eval_comp]
      exact heta0.trans (monotone_eval_nat theorem27TestBitsPoly hQ_len)
    · have hz : (2 : ℝ) ^ (-((theorem31EndpointBitsPoly.eval w.length : ℕ) : ℤ)) ≤
          (2 : ℝ) ^ (-((theorem27EndpointBitsPoly.eval
            (encodePackedRows ⟨n + s, 3 * s + r + 2, Q⟩).length : ℕ) : ℤ)) := by
        rw [theorem31EndpointBitsPoly, Polynomial.eval_comp, zpow_neg, zpow_neg,
          zpow_natCast, zpow_natCast]
        exact inv_anti₀ (by positivity)
          (two_pow_real_mono (monotone_eval_nat theorem27EndpointBitsPoly hQ_len))
      exact hz.trans hend0

/-- In fixed dimension `n`, `matrixExponent n b ρ` and all `lemma25_complete` test
polynomial bit-widths on Theorem 31's extended matrix `Q : Rows (n + s) (3 * s + r + 2)`
are bounded by an affine function of `(b + ρ)` (for `r < 2 ^ ρ`). -/
theorem theorem31_fixed_dim_testBits_affine (n : ℕ) :
    ∃ d_max α β : ℕ,
      ∀ {r s b ρ s' rk : ℕ},
        s ≤ 2 * n + 1 → r < 2 ^ ρ → s' ≤ 3 * s + r + 2 → rk ≤ n + s →
        let bQ := IntegerHull.matrixExponent n b ρ
        let m := normalizedBits rk (bQ + 2) (s'.log2 + 1)
        let D_phi := Program.boundDegree (rk + 1) (2 * rk)
        let B_phi := rowBits (rk + 1) (2 * rk) (m + (bQ + 1))
        let B_eta := rowBits (rk + 1) (2 * rk) (s'.log2 + 1 + m)
        4 * D_phi ≤ d_max ∧
        testBits D_phi B_phi ≤ α * (b + ρ) + β ∧
        testBits D_phi B_eta ≤ α * (b + ρ) + β := by
  obtain ⟨d_max, α0, β0, haff⟩ := fixed_dim_testBits_affine (3 * n + 1)
  refine ⟨d_max, α0 * (4 * n + 3),
    α0 * (2 * n + (4 * n + 1) + (4 * n + 2) * (4 * n + 1) + (6 * n + 6) + 1) + β0,
    fun {r s b ρ s' rk} hs hr hs' hrk => ?_⟩
  have hrk' : rk ≤ 3 * n + 1 := hrk.trans (by omega)
  have hbQ_eq : IntegerHull.matrixExponent n b ρ =
      (4 * n + 2) * b + ρ + (2 * n + (4 * n + 1) + (4 * n + 2) * (4 * n + 1)) := by
    unfold IntegerHull.matrixExponent IntegerHull.Box.auxExponent
      IntegerHull.Box.edgeBits IntegerHull.Box.rayExponent
    ring
  have hs'_le : s' ≤ 2 ^ ρ + (6 * n + 5) := by omega
  have hlog : s'.log2 ≤ ρ + (6 * n + 6) := by
    have hpow : 2 ^ ρ + (6 * n + 5) ≤ 2 ^ (ρ + (6 * n + 6)) := by
      have h1 : 2 ^ ρ ≤ 2 ^ (ρ + (6 * n + 5)) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
      have h2 : 6 * n + 5 ≤ 2 ^ (6 * n + 5) := Nat.lt_two_pow_self.le
      have h3 : 2 ^ (6 * n + 5) ≤ 2 ^ (ρ + (6 * n + 5)) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
      have h4 : 2 ^ (ρ + (6 * n + 5)) + 2 ^ (ρ + (6 * n + 5)) = 2 ^ (ρ + (6 * n + 6)) := by
        rw [show ρ + (6 * n + 6) = (ρ + (6 * n + 5)) + 1 by omega, pow_succ]
        ring
      omega
    exact log2_le_of_le_two_pow (hs'_le.trans hpow)
  have hstep := haff (r := 3 * s + r + 2) (s' := s') (b := IntegerHull.matrixExponent n b ρ + 1)
    (rk := rk) hs' hrk'
  have hlog_big : (3 * s + r + 2).log2 ≤ ρ + (6 * n + 6) := by
    have hpow : 3 * s + r + 2 ≤ 2 ^ (ρ + (6 * n + 6)) := by
      have h1 : 2 ^ ρ ≤ 2 ^ (ρ + (6 * n + 5)) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
      have h2 : 6 * n + 5 ≤ 2 ^ (6 * n + 5) := Nat.lt_two_pow_self.le
      have h3 : 2 ^ (6 * n + 5) ≤ 2 ^ (ρ + (6 * n + 5)) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
      have h4 : 2 ^ (ρ + (6 * n + 5)) + 2 ^ (ρ + (6 * n + 5)) = 2 ^ (ρ + (6 * n + 6)) := by
        rw [show ρ + (6 * n + 6) = (ρ + (6 * n + 5)) + 1 by omega, pow_succ]
        ring
      omega
    exact log2_le_of_le_two_pow hpow
  have hmain : (4 * n + 2) * b + ρ + (2 * n + (4 * n + 1) + (4 * n + 2) * (4 * n + 1)) + 1 +
      (3 * s + r + 2).log2 ≤
      (4 * n + 3) * (b + ρ) +
        (2 * n + (4 * n + 1) + (4 * n + 2) * (4 * n + 1) + (6 * n + 6) + 1) := by
    nlinarith
  have hlin : α0 * (IntegerHull.matrixExponent n b ρ + 1 + (3 * s + r + 2).log2) + β0 ≤
      α0 * (4 * n + 3) * (b + ρ) +
        (α0 * (2 * n + (4 * n + 1) + (4 * n + 2) * (4 * n + 1) + (6 * n + 6) + 1) + β0) := by
    rw [hbQ_eq]
    calc
      α0 * ((4 * n + 2) * b + ρ + (2 * n + (4 * n + 1) + (4 * n + 2) * (4 * n + 1)) + 1 +
          (3 * s + r + 2).log2) + β0
          ≤ α0 * ((4 * n + 3) * (b + ρ) +
              (2 * n + (4 * n + 1) + (4 * n + 2) * (4 * n + 1) + (6 * n + 6) + 1)) + β0 := by
            gcongr
      _ = α0 * (4 * n + 3) * (b + ρ) +
            (α0 * (2 * n + (4 * n + 1) + (4 * n + 2) * (4 * n + 1) + (6 * n + 6) + 1) + β0) := by
            ring
  exact ⟨hstep.1, hstep.2.1.trans hlin, hstep.2.2.trans hlin⟩

end Theorem31Cutoff

section Theorem32Lemma33Cutoff

/-- Explicit `Polynomial ℕ` bounding `midpointWidth n L` in `n + L`. -/
noncomputable def midpointWidthPoly : Polynomial ℕ :=
  let rev := lemma34RevWidthPoly.comp (Polynomial.X + Polynomial.C 1)
  Polynomial.X + (Polynomial.C 1 + Polynomial.C 2 * rev) +
    ((Polynomial.X + (Polynomial.X + (Polynomial.C 2 + Polynomial.C 2 * rev)) + Polynomial.C 3) *
      (Polynomial.X + Polynomial.C 1) + Polynomial.C 1)

theorem midpointWidth_le_poly (n L : ℕ) :
    midpointWidth n L ≤ midpointWidthPoly.eval (n + L) := by
  have hrev : reverseWidth n (L + 1) ≤
      (lemma34RevWidthPoly.comp (Polynomial.X + Polynomial.C 1)).eval (n + L) := by
    rw [Polynomial.eval_comp]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact (widths_le_polys n 0 (L + 1)).2.2.1.trans
      (monotone_eval_nat lemma34RevWidthPoly (by omega))
  have hn : n ≤ n + L := Nat.le_add_right n L
  have hL : L ≤ n + L := Nat.le_add_left L n
  unfold midpointWidth sumWidth midpointWidthPoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  gcongr

/-- Explicit `Polynomial ℕ` bounding `K = 2 * scale n L D + L + 2` in `w.length`
when `L ≤ 3 * w.length + 4` and `D ≤ pD.eval w.length`. -/
noncomputable def theorem32ScaleKPoly (pD : Polynomial ℕ) : Polynomial ℕ :=
  let pL := Polynomial.C 3 * Polynomial.X + Polynomial.C 4
  let pMid := midpointWidthPoly.comp (Polynomial.X + pL) + Polynomial.C 1
  Polynomial.C 2 * (pD + pMid) + pL + Polynomial.C 2

/-- Explicit `Polynomial ℕ` bounding both the `runtimeExponent` / `bound` exponent and
the `Vertex` bit-width of `scaleCheck` / `runtimeCheck` in `w.length`, given a
polynomial `pD` bounding `Degree24` bit-width `D`. -/
noncomputable def theorem32Lemma33Poly (pD : Polynomial ℕ) : Polynomial ℕ :=
  theorem32ExponentPoly.comp (Polynomial.X + theorem32ScaleKPoly pD)

private theorem inputBits_mono {n r L₁ L₂ : ℕ} {P : Rows n r}
    (h : InputBits P L₁) (hle : L₁ ≤ L₂) : InputBits P L₂ :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) hle),
   fun i j => (h.2.1 i j).trans (Nat.pow_le_pow_right (by decide) hle),
   fun i j => (h.2.2 i j).trans (Nat.pow_le_pow_right (by decide) hle)⟩

/-- **Unified Theorem 32 + Lemma 33 Polynomial-Space Cutoff**:
Given `P : Rows n r` with `w := encodePackedRows ⟨n, r, P⟩`, `L := max (inputWidth P) w.length`,
and `degree : Degree24 (qrows P.A) (qrows P.B) (midpointWidth n L + 1) D` with `D ≤ pD.eval w.length`:
1. `scaleCheck P L (scale n L D) = true ↔ FiniteRuntime P`.
2. If `FiniteRuntime P`, every integer path length satisfies
   `k < 2 ^ runtimeExponent n L (scale n L D) ≤ 2 ^ (theorem32Lemma33Poly pD).eval w.length`.
3. The underlying path-length cutoff `bound n (inputWidth P) (2^W) (slackCap (2^W) (2^W) (2^L))`
   is at most `2 ^ (theorem32Lemma33Poly pD).eval w.length`.
4. The `Vertex` bit-width `modulusWidth n (inputWidth P) * n + K * r * (n + 1)` of
   `timeCheck` / `scaleCheck` is at most `(theorem32Lemma33Poly pD).eval w.length`. -/
theorem theorem32_lemma33_polynomial_space_cutoff {n r D : ℕ} (P : Rows n r)
    (pD : Polynomial ℕ)
    (hD : D ≤ pD.eval (encodePackedRows ⟨n, r, P⟩).length)
    (degree : Degree24 (qrows P.A) (qrows P.B)
      (midpointWidth n (max (inputWidth P) (encodePackedRows ⟨n, r, P⟩).length) + 1) D) :
    let w := encodePackedRows ⟨n, r, P⟩
    let L := max (inputWidth P) w.length
    let W := scale n L D
    let K := 2 * W + L + 2
    (scaleCheck P L W = true ↔ FiniteRuntime P) ∧
    (FiniteRuntime P → ∀ k, Length P k → k < 2 ^ runtimeExponent n L W) ∧
    bound n (inputWidth P) (2 ^ W) (slackCap (2 ^ W) (2 ^ W) (2 ^ L)) ≤
      2 ^ (theorem32Lemma33Poly pD).eval w.length ∧
    modulusWidth n (inputWidth P) * n + K * r * (n + 1) ≤
      (theorem32Lemma33Poly pD).eval w.length ∧
    W ≤ (theorem32ScaleKPoly pD).eval w.length ∧
    K ≤ (theorem32ScaleKPoly pD).eval w.length := by
  intro w L W K
  have hconv := encodePackedRows_converse_bounds P
  have hbits : InputBits P L := inputBits_mono (input_bits P) (le_max_left _ _)
  have hL_le : L ≤ 3 * w.length + 4 := max_le hconv.2.2.2.2 (by omega)
  have hc : ∀ i, -((2 : ℤ) ^ L) ≤ P.rhs i := fun i => by
    have hnat : (P.rhs i).natAbs ≤ 2 ^ w.length := (hconv.2.2.2.1 i).1
    have hz : -((2 : ℤ) ^ w.length) ≤ P.rhs i := by
      have : |P.rhs i| ≤ (2 : ℤ) ^ w.length := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hnat
      exact (abs_le.mp this).1
    have hpow : (2 : ℤ) ^ w.length ≤ (2 : ℤ) ^ L :=
      pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    linarith
  obtain ⟨hcheck, htime⟩ := time_of_degree P hbits hc degree
  have hmid : midpointWidth n L + 1 ≤
      (midpointWidthPoly.comp (Polynomial.X + (Polynomial.C 3 * Polynomial.X + Polynomial.C 4)) +
        Polynomial.C 1).eval w.length := by
    rw [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_C]
    have h1 := midpointWidth_le_poly n L
    have hnL : n + L ≤ w.length + (3 * w.length + 4) := Nat.add_le_add hconv.1 hL_le
    have h2 : n + L ≤
        (Polynomial.X + (Polynomial.C 3 * Polynomial.X + Polynomial.C 4)).eval w.length := by
      simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using hnL
    exact Nat.add_le_add_right (h1.trans (monotone_eval_nat midpointWidthPoly h2)) 1
  have hW_le : W ≤ (pD + (midpointWidthPoly.comp
      (Polynomial.X + (Polynomial.C 3 * Polynomial.X + Polynomial.C 4)) + Polynomial.C 1)).eval w.length := by
    rw [Polynomial.eval_add]
    exact max_le (hD.trans (Nat.le_add_right _ _)) (hmid.trans (Nat.le_add_left _ _))
  have hK_le : K ≤ (theorem32ScaleKPoly pD).eval w.length := by
    have hL' : L ≤ (Polynomial.C 3 * Polynomial.X + Polynomial.C 4).eval w.length := by
      simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using hL_le
    dsimp only [K]
    rw [theorem32ScaleKPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hL' hW_le ⊢
    omega
  have hW_le_K : W ≤ (theorem32ScaleKPoly pD).eval w.length :=
    (show W ≤ K by dsimp [K]; omega).trans hK_le
  have hD_pow : 2 ^ W ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by dsimp [K]; omega)
  have hU_pow : slackCap (2 ^ W) (2 ^ W) (2 ^ L) + 1 ≤ 2 ^ K := by
    have hpos : 0 < 2 ^ W := Nat.pow_pos (by decide)
    have ha : 2 ^ W + 1 ≤ 2 ^ (W + 1) := by rw [pow_succ]; omega
    have d := Nat.mul_le_mul_right (2 ^ W) (Nat.mul_le_mul_right (2 ^ L) ha)
    rw [← pow_add, ← pow_add, show W + 1 + L + W = 2 * W + L + 1 by omega] at d
    have hpow : 0 < 2 ^ (2 * W + L + 1) := Nat.pow_pos (by decide)
    change (2 ^ W + 1) * 2 ^ L * 2 ^ W + 1 ≤ 2 ^ (2 * W + L + 2)
    rw [pow_succ 2 (2 * W + L + 1)]
    omega
  obtain ⟨hb_le, hv_le⟩ := theorem32_spaceCutoff_polyBounded P hD_pow hU_pow
  have hmono : theorem32ExponentPoly.eval (w.length + K) ≤
      (theorem32Lemma33Poly pD).eval w.length := by
    rw [theorem32Lemma33Poly, Polynomial.eval_comp]
    apply monotone_eval_nat theorem32ExponentPoly
    rw [Polynomial.eval_add, Polynomial.eval_X]
    exact Nat.add_le_add_left hK_le w.length
  exact ⟨hcheck, htime,
    hb_le.trans (Nat.pow_le_pow_right (by decide) hmono),
    hv_le.trans hmono, hW_le_K, hK_le⟩

/-- Specialization of `theorem32_lemma33_polynomial_space_cutoff` to Lemma 33's
Pólya degree exponent `D = polyaCutoffBits n L H_bits` (with `H_bits ≤ pH.eval w.length`),
combining `paperPolyaCutoff_polyExp_bound` with `theorem32_spaceCutoff_polyBounded`. -/
theorem theorem32_lemma33_polya_cutoff {n r H_bits : ℕ} (P : Rows n r)
    (pH : Polynomial ℕ)
    (hH : H_bits ≤ pH.eval (encodePackedRows ⟨n, r, P⟩).length)
    (degree : Degree24 (qrows P.A) (qrows P.B)
      (midpointWidth n (max (inputWidth P) (encodePackedRows ⟨n, r, P⟩).length) + 1)
      (polyaCutoffBits n (max (inputWidth P) (encodePackedRows ⟨n, r, P⟩).length) H_bits)) :
    let w := encodePackedRows ⟨n, r, P⟩
    let L := max (inputWidth P) w.length
    let D := polyaCutoffBits n L H_bits
    let W := scale n L D
    let K := 2 * W + L + 2
    ∃ pD : Polynomial ℕ,
      paperPolyaCutoff n L H_bits ≤ 2 ^ D ∧
      D ≤ pD.eval w.length ∧
      (scaleCheck P L W = true ↔ FiniteRuntime P) ∧
      (FiniteRuntime P → ∀ k, Length P k → k < 2 ^ runtimeExponent n L W) ∧
      bound n (inputWidth P) (2 ^ W) (slackCap (2 ^ W) (2 ^ W) (2 ^ L)) ≤
        2 ^ (theorem32Lemma33Poly pD).eval w.length ∧
      modulusWidth n (inputWidth P) * n + K * r * (n + 1) ≤
        (theorem32Lemma33Poly pD).eval w.length := by
  intro w L D W K
  obtain ⟨pP, hpP⟩ := polyaCutoffBits_polyBounded
  let pL := Polynomial.C 3 * Polynomial.X + Polynomial.C 4
  let pD := pP.comp (Polynomial.X + pL + pH)
  have hconv := encodePackedRows_converse_bounds P
  have hL_le : L ≤ 3 * w.length + 4 := max_le hconv.2.2.2.2 (by omega)
  have hD_le : D ≤ pD.eval w.length := by
    rw [Polynomial.eval_comp]
    refine (hpP n L H_bits).trans (monotone_eval_nat pP ?_)
    simp only [pL, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hn_le : n ≤ w.length := hconv.1
    have hH' : H_bits ≤ pH.eval w.length := hH
    omega
  obtain ⟨hc, ht, hb, hv, _, _⟩ :=
    theorem32_lemma33_polynomial_space_cutoff P pD hD_le degree
  exact ⟨pD, paperPolyaCutoff_le_pow n L H_bits, hD_le, hc, ht, hb, hv⟩

/-- Fixed-dimension `O_n(L)` linear-exponent theorem for Theorem 32 + Lemma 33:
for fixed `n`, if `D ≤ αD * L + βD`, then `runtimeExponent n L (scale n L D)` is linear
in `L` (`O_n(L)`, independent of `r`), and the `Vertex` bit-width is linear in `L` for
fixed `(n, r)` (`O_{n,r}(L)`). -/
theorem theorem32_lemma33_fixed_dim_linear_cutoff (n αD βD : ℕ) :
    ∃ αE βE αV βV : ℕ,
      ∀ {r L D : ℕ}, D ≤ αD * L + βD →
        let W := scale n L D
        let K := 2 * W + L + 2
        runtimeExponent n L W ≤ αE * L + βE ∧
        modulusWidth n L * n + K * r * (n + 1) ≤ (αV * L + βV) * (r + 1) := by
  obtain ⟨αM, βM, hM⟩ := midpointWidth_linear n
  obtain ⟨αR, βR, hR⟩ := runtimeExponent_joint_linear n
  let αW := max αD αM
  let βW := max βD (βM + 1)
  refine ⟨αR * (αW + 1) + βR, αR * βW + βR,
    ((n + (n + 1) * n + 3) * n) * n + (2 * αW + 1) * (n + 1),
    modulusWidth n 0 * n + (2 * βW + 2) * (n + 1), fun {r L D} hD => ?_⟩
  intro W K
  have hmid : midpointWidth n L + 1 ≤ αW * L + βW := by
    have := hM L
    have h1 : αM * L ≤ αW * L := Nat.mul_le_mul_right L (le_max_right _ _)
    have h2 : βM + 1 ≤ βW := le_max_right _ _
    omega
  have hD' : D ≤ αW * L + βW := by
    have h1 : αD * L ≤ αW * L := Nat.mul_le_mul_right L (le_max_left _ _)
    have h2 : βD ≤ βW := le_max_left _ _
    omega
  have hW : W ≤ αW * L + βW := max_le hD' hmid
  have hrun : runtimeExponent n L W ≤ (αR * (αW + 1) + βR) * L + (αR * βW + βR) := by
    have h1 := hR L W
    have hLW : αR * (L + W) + βR ≤ αR * (L + (αW * L + βW)) + βR := by
      gcongr
    calc
      runtimeExponent n L W ≤ αR * (L + (αW * L + βW)) + βR := h1.trans hLW
      _ = αR * (αW + 1) * L + (αR * βW + βR) := by ring
      _ ≤ (αR * (αW + 1) + βR) * L + (αR * βW + βR) := by nlinarith
  have hmod : modulusWidth n L * n =
      ((n + (n + 1) * n + 3) * n) * n * L + modulusWidth n 0 * n := by
    rw [(widths_affine n L).2]
    ring
  have hK : K ≤ (2 * αW + 1) * L + (2 * βW + 2) := by
    dsimp [K]
    nlinarith [hW]
  have hv : modulusWidth n L * n + K * r * (n + 1) ≤
      ((((n + (n + 1) * n + 3) * n) * n + (2 * αW + 1) * (n + 1)) * L +
        (modulusWidth n 0 * n + (2 * βW + 2) * (n + 1))) * (r + 1) := by
    have hmod_le : modulusWidth n L * n ≤
        (((n + (n + 1) * n + 3) * n) * n * L + modulusWidth n 0 * n) * (r + 1) := by
      rw [hmod]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
    have hK_le : K * r * (n + 1) ≤
        ((2 * αW + 1) * (n + 1) * L + (2 * βW + 2) * (n + 1)) * (r + 1) := by
      calc
        K * r * (n + 1) ≤ ((2 * αW + 1) * L + (2 * βW + 2)) * (r + 1) * (n + 1) := by
          gcongr; exact Nat.le_succ r
        _ = ((2 * αW + 1) * (n + 1) * L + (2 * βW + 2) * (n + 1)) * (r + 1) := by ring
    calc
      modulusWidth n L * n + K * r * (n + 1)
          ≤ (((n + (n + 1) * n + 3) * n) * n * L + modulusWidth n 0 * n) * (r + 1) +
              ((2 * αW + 1) * (n + 1) * L + (2 * βW + 2) * (n + 1)) * (r + 1) :=
            Nat.add_le_add hmod_le hK_le
      _ = ((((n + (n + 1) * n + 3) * n) * n + (2 * αW + 1) * (n + 1)) * L +
            (modulusWidth n 0 * n + (2 * βW + 2) * (n + 1))) * (r + 1) := by ring
  exact ⟨hrun, hv⟩

end Theorem32Lemma33Cutoff

end SLC.Quantitative24

