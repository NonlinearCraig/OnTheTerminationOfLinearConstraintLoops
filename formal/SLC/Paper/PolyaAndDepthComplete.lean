import SLC.Paper.AffinePolyaAverageVariance
import SLC.Paper.IntegerHullComplete
import SLC.Paper.SaturatedUpper

/-!
# Complete Assembled Lemma 26 and Unconditional Theorem 31

This file closes two assembly gaps in the paper formalization:

1. In `SLC.Saturated.Averaging`, it defines explicit natural-number degree
   cutoffs `cutoffN_general` and `cutoffN` and assembles all Bernstein
   averaging bounds of Lemma 26 (`Grid.average`, `explicit_precision`, and
   `objective_error`) into `lemma26_assembled`, `lemma26_assembled_specialized`,
   and the strict positivity / polynomial-degree cutoff theorems
   `lemma26_positive_objective` and `lemma26_positive_objective_specialized`.

2. In `SLC.IntegerHull`, it bridges `Separations.Over` / `IntegerHull.Depth` /
   `IntegerHull.RealDepth` to `Saturated.FiniteDepth` via
   `depth_exists_iff_finiteDepth` and combines `Ranking.HasDepth`,
   `theorem31_rows`, `theorem31_certificate`, and `Saturated.theorem27_rat`
   into the unconditional multi-way characterization `theorem31_complete`.
-/

namespace SLC.Saturated.Averaging

open Finset Polynomial
noncomputable section

/-- Explicit degree cutoff for Lemma 26 with general middle margin `δ > 0`. -/
def cutoffN_general (D : ℕ) (H ρ δ ε : ℝ) : ℕ :=
  max 2 (max (⌈2 * (D : ℝ) / ρ⌉₊ + 1)
    (max (⌈2 * H * ((D : ℝ) + (D : ℝ) ^ 2) / δ⌉₊ + 1)
      (⌈(H / (2 * ε)) ^ 2⌉₊ + 1)))

/-- Explicit degree cutoff for Lemma 26 specialized to `δ = H⁻¹`. -/
def cutoffN (D : ℕ) (H ρ ε : ℝ) : ℕ :=
  max 2 (max (⌈2 * (D : ℝ) / ρ⌉₊ + 1)
    (max (⌈H ^ 2 * ((D : ℝ) + (D : ℝ) ^ 2)⌉₊ + 1)
      (⌈(H / (2 * ε)) ^ 2⌉₊ + 1)))

private theorem cutoffN_general_mesh {D N : ℕ} {H ρ δ ε : ℝ} (hρ : 0 < ρ)
    (hN : cutoffN_general D H ρ δ ε ≤ N) : (D : ℝ) / N < ρ / 2 := by
  have h2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hceil : ⌈2 * (D : ℝ) / ρ⌉₊ + 1 ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hlt : 2 * (D : ℝ) / ρ < (N : ℝ) := by
    have h1 : 2 * (D : ℝ) / ρ ≤ (⌈2 * (D : ℝ) / ρ⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : (⌈2 * (D : ℝ) / ρ⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hceil
    linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [div_lt_div_iff₀ hNpos (by positivity : (0 : ℝ) < 2)]
  have hmul := (div_lt_iff₀ hρ).mp hlt
  linarith

private theorem cutoffN_mesh {D N : ℕ} {H ρ ε : ℝ} (hρ : 0 < ρ)
    (hN : cutoffN D H ρ ε ≤ N) : (D : ℝ) / N < ρ / 2 := by
  have h2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hceil : ⌈2 * (D : ℝ) / ρ⌉₊ + 1 ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hlt : 2 * (D : ℝ) / ρ < (N : ℝ) := by
    have h1 : 2 * (D : ℝ) / ρ ≤ (⌈2 * (D : ℝ) / ρ⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : (⌈2 * (D : ℝ) / ρ⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hceil
    linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [div_lt_div_iff₀ hNpos (by positivity : (0 : ℝ) < 2)]
  have hmul := (div_lt_iff₀ hρ).mp hlt
  linarith

private theorem cutoffN_general_precision {D N : ℕ} {H ρ δ ε : ℝ}
    (hH : 0 ≤ H) (hδ : 0 < δ) (hN : cutoffN_general D H ρ δ ε ≤ N) :
    H * D / N + H * D * (D - 1) / ((N + D : ℕ) : ℝ) < δ := by
  have h2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp [hδ]
  have hD1 : (0 : ℝ) ≤ (D : ℝ) - 1 := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have htop : H * D * (D - 1) / ((N + D : ℕ) : ℝ) ≤ H * D * D / N := by
    calc
      H * D * (D - 1) / ((N + D : ℕ) : ℝ)
          ≤ H * D * D / ((N + D : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
      _ ≤ H * D * D / N :=
            div_le_div_of_nonneg_left (by positivity) hNpos
              (Nat.cast_le.mpr (Nat.le_add_right N D))
  have hsum : H * D / N + H * D * D / N ≤ 2 * H * ((D : ℝ) + (D : ℝ) ^ 2) / N := by
    have hnn : 0 ≤ H * ((D : ℝ) + (D : ℝ) ^ 2) / N := by positivity
    calc
      H * D / N + H * D * D / N = H * ((D : ℝ) + (D : ℝ) ^ 2) / N := by ring
      _ ≤ 2 * (H * ((D : ℝ) + (D : ℝ) ^ 2) / N) := by linarith
      _ = 2 * H * ((D : ℝ) + (D : ℝ) ^ 2) / N := by ring
  have hceil : ⌈2 * H * ((D : ℝ) + (D : ℝ) ^ 2) / δ⌉₊ + 1 ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hlt : 2 * H * ((D : ℝ) + (D : ℝ) ^ 2) / δ < (N : ℝ) := by
    have h1 : 2 * H * ((D : ℝ) + (D : ℝ) ^ 2) / δ ≤
        (⌈2 * H * ((D : ℝ) + (D : ℝ) ^ 2) / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : (⌈2 * H * ((D : ℝ) + (D : ℝ) ^ 2) / δ⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast hceil
    linarith
  have hlt' : 2 * H * ((D : ℝ) + (D : ℝ) ^ 2) / N < δ := by
    rw [div_lt_iff₀ hNpos]
    have := (div_lt_iff₀ hδ).mp hlt
    linarith
  exact lt_of_le_of_lt (add_le_add_right htop _) (lt_of_le_of_lt hsum hlt')

private theorem midpoint_error_of_le {D N : ℕ} {b : ℕ → ℝ → ℝ} {H ε : ℝ}
    (hc : Control D b H) (hε : 0 < ε) (h2 : 2 ≤ N)
    (hceil : ⌈(H / (2 * ε)) ^ 2⌉₊ + 1 ≤ N) :
    |(average N D b).eval 1 / 2 ^ (N + D) - objective D b (1 / 2)| < ε := by
  have hNpos : 0 < N := by omega
  have herr := objective_error hNpos hc
  rcases eq_or_lt_of_le hc.nonneg with rfl | hH
  · simp only [zero_div] at herr
    exact lt_of_le_of_lt herr hε
  have hsq : (H / (2 * ε)) ^ 2 < (N : ℝ) := by
    have h1 : (H / (2 * ε)) ^ 2 ≤ (⌈(H / (2 * ε)) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : (⌈(H / (2 * ε)) ^ 2⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hceil
    linarith
  have hsqrt : H / (2 * ε) < Real.sqrt N := Real.lt_sqrt_of_sq_lt hsq
  have hsp : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNpos)
  have hstep : H / (2 * Real.sqrt N) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hsqrt
    linarith
  exact lt_of_le_of_lt herr hstep

/-- Assembled Lemma 26 with an explicit cutoff `cutoffN_general D H ρ δ ε`
and general middle margin `δ > 0`: for every `N ≥ cutoffN_general D H ρ δ ε`,
the degree-elevated Bernstein average satisfies all four Pólya certificate
conditions and approximates `objective D b (1/2)` within `ε`. -/
theorem lemma26_assembled {D N : ℕ} {b : ℕ → ℝ → ℝ} {H ρ δ ε : ℝ}
    (g : Grid D b H ρ δ) (hρ : 0 < ρ) (hδ : 0 < δ) (hε : 0 < ε)
    (hN : cutoffN_general D H ρ δ ε ≤ N) :
    (∀ l, 0 ≤ (average N D b).coeff l) ∧
    average N D b ≠ 0 ∧
    (average N D b).coeff 0 = b 0 0 ∧
    (average N D b).support ⊆ range (N + D + 1) ∧
    |(average N D b).eval 1 / 2 ^ (N + D) - objective D b (1 / 2)| < ε := by
  have h2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hmesh : (D : ℝ) / N < ρ / 2 := cutoffN_general_mesh hρ hN
  have hprec : H * D / N + H * D * (D - 1) / ((N + D : ℕ) : ℝ) < δ :=
    cutoffN_general_precision g.control.nonneg hδ hN
  have havg := g.average h2 hmesh hprec
  have hceil : ⌈(H / (2 * ε)) ^ 2⌉₊ + 1 ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  exact ⟨havg.1, havg.2.1, havg.2.2.1, havg.2.2.2,
    midpoint_error_of_le g.control hε h2 hceil⟩

/-- Assembled Lemma 26 specialized to `δ = H⁻¹` (`0 < H`), matching
`explicit_precision` with the cutoff `cutoffN D H ρ ε`. -/
theorem lemma26_assembled_specialized {D N : ℕ} {b : ℕ → ℝ → ℝ} {H ρ ε : ℝ}
    (g : Grid D b H ρ H⁻¹) (hH : 0 < H) (hρ : 0 < ρ) (hε : 0 < ε)
    (hN : cutoffN D H ρ ε ≤ N) :
    (∀ l, 0 ≤ (average N D b).coeff l) ∧
    average N D b ≠ 0 ∧
    (average N D b).coeff 0 = b 0 0 ∧
    (average N D b).support ⊆ range (N + D + 1) ∧
    |(average N D b).eval 1 / 2 ^ (N + D) - objective D b (1 / 2)| < ε := by
  have h2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hmesh : (D : ℝ) / N < ρ / 2 := cutoffN_mesh hρ hN
  have hceilP : ⌈H ^ 2 * ((D : ℝ) + (D : ℝ) ^ 2)⌉₊ + 1 ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hcap : H ^ 2 * ((D : ℝ) + (D : ℝ) ^ 2) < (N : ℝ) := by
    have h1 : H ^ 2 * ((D : ℝ) + (D : ℝ) ^ 2) ≤
        (⌈H ^ 2 * ((D : ℝ) + (D : ℝ) ^ 2)⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : (⌈H ^ 2 * ((D : ℝ) + (D : ℝ) ^ 2)⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast hceilP
    linarith
  have hprec := explicit_precision (by omega : 0 < N) hH hcap
  have havg := g.average h2 hmesh hprec
  have hceilE : ⌈(H / (2 * ε)) ^ 2⌉₊ + 1 ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  exact ⟨havg.1, havg.2.1, havg.2.2.1, havg.2.2.2,
    midpoint_error_of_le g.control hε h2 hceilE⟩

private theorem natCast_ceil_add_one_le {x : ℝ} (hx : 0 ≤ x) :
    ((⌈x⌉₊ + 1 : ℕ) : ℝ) ≤ x + 2 := by
  have hlt := Nat.ceil_lt_add_one hx
  push_cast
  linarith

/-- Polynomial upper bound on `cutoffN_general D H ρ δ ε` in `D, H, ρ⁻¹, δ⁻¹, ε⁻¹`. -/
theorem cutoffN_general_le {D : ℕ} {H ρ δ ε : ℝ}
    (hH : 0 ≤ H) (hρ : 0 < ρ) (hδ : 0 < δ) :
    (cutoffN_general D H ρ δ ε : ℝ) ≤
      2 + 2 * (D : ℝ) * ρ⁻¹ + 2 * H * ((D : ℝ) + (D : ℝ) ^ 2) * δ⁻¹ + (H * (2 * ε)⁻¹) ^ 2 := by
  have hA : 0 ≤ 2 * (D : ℝ) / ρ := by positivity
  have hB : 0 ≤ 2 * H * ((D : ℝ) + (D : ℝ) ^ 2) / δ := by positivity
  have hC : 0 ≤ (H / (2 * ε)) ^ 2 := by positivity
  have hb1 : ((⌈2 * (D : ℝ) / ρ⌉₊ + 1 : ℕ) : ℝ) ≤ 2 * (D : ℝ) / ρ + 2 :=
    natCast_ceil_add_one_le hA
  have hb2 : ((⌈2 * H * ((D : ℝ) + (D : ℝ) ^ 2) / δ⌉₊ + 1 : ℕ) : ℝ) ≤
      2 * H * ((D : ℝ) + (D : ℝ) ^ 2) / δ + 2 := natCast_ceil_add_one_le hB
  have hb3 : ((⌈(H / (2 * ε)) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ (H / (2 * ε)) ^ 2 + 2 :=
    natCast_ceil_add_one_le hC
  simp only [cutoffN_general, Nat.cast_max, max_le_iff, div_eq_mul_inv] at hb1 hb2 hb3 hA hB hC ⊢
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Polynomial upper bound on `cutoffN D H ρ ε` in `D, H, ρ⁻¹, ε⁻¹`. -/
theorem cutoffN_le {D : ℕ} {H ρ ε : ℝ} (hρ : 0 < ρ) :
    (cutoffN D H ρ ε : ℝ) ≤
      2 + 2 * (D : ℝ) * ρ⁻¹ + H ^ 2 * ((D : ℝ) + (D : ℝ) ^ 2) + (H * (2 * ε)⁻¹) ^ 2 := by
  have hA : 0 ≤ 2 * (D : ℝ) / ρ := by positivity
  have hB : 0 ≤ H ^ 2 * ((D : ℝ) + (D : ℝ) ^ 2) := by positivity
  have hC : 0 ≤ (H / (2 * ε)) ^ 2 := by positivity
  have hb1 : ((⌈2 * (D : ℝ) / ρ⌉₊ + 1 : ℕ) : ℝ) ≤ 2 * (D : ℝ) / ρ + 2 :=
    natCast_ceil_add_one_le hA
  have hb2 : ((⌈H ^ 2 * ((D : ℝ) + (D : ℝ) ^ 2)⌉₊ + 1 : ℕ) : ℝ) ≤
      H ^ 2 * ((D : ℝ) + (D : ℝ) ^ 2) + 2 := natCast_ceil_add_one_le hB
  have hb3 : ((⌈(H / (2 * ε)) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ (H / (2 * ε)) ^ 2 + 2 :=
    natCast_ceil_add_one_le hC
  simp only [cutoffN, Nat.cast_max, max_le_iff, div_eq_mul_inv] at hb1 hb3 hA hC ⊢
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem eval_one_lower_of_close {N D : ℕ} {b : ℕ → ℝ → ℝ}
    (h2 : 2 ≤ N) (hobj : 0 < objective D b (1 / 2))
    (hclose : |(average N D b).eval 1 / 2 ^ (N + D) - objective D b (1 / 2)| <
      objective D b (1 / 2) / 2) :
    (2 : ℝ) ^ (N + D - 1) * objective D b (1 / 2) < (average N D b).eval 1 ∧
    0 < (average N D b).eval 1 := by
  have hlow : objective D b (1 / 2) / 2 < (average N D b).eval 1 / 2 ^ (N + D) := by
    linarith [(abs_lt.mp hclose).1]
  have hmul : (2 : ℝ) ^ (N + D) * (objective D b (1 / 2) / 2) < (average N D b).eval 1 := by
    rwa [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (N + D)), mul_comm] at hlow
  have hpow : (2 : ℝ) ^ (N + D) * (objective D b (1 / 2) / 2) =
      (2 : ℝ) ^ (N + D - 1) * objective D b (1 / 2) := by
    have hnd : N + D = (N + D - 1) + 1 := by omega
    conv_lhs => rw [hnd, pow_succ]
    ring
  rw [hpow] at hmul
  exact ⟨hmul, lt_trans (by positivity) hmul⟩

/-- Positive-objective version of Lemma 26: for any `N ≥ cutoffN_general D H ρ δ (objective D b (1/2) / 2)`,
all four Pólya certificate conditions hold and `(average N D b).eval 1` is strictly positive
(exceeding `2 ^ (N + D - 1) * objective D b (1/2)`). -/
theorem lemma26_positive_objective_from {D N : ℕ} {b : ℕ → ℝ → ℝ} {H ρ δ : ℝ}
    (g : Grid D b H ρ δ) (hρ : 0 < ρ) (hδ : 0 < δ) (hobj : 0 < objective D b (1 / 2))
    (hN : cutoffN_general D H ρ δ (objective D b (1 / 2) / 2) ≤ N) :
    (∀ l, 0 ≤ (average N D b).coeff l) ∧
    average N D b ≠ 0 ∧
    (average N D b).coeff 0 = b 0 0 ∧
    (average N D b).support ⊆ range (N + D + 1) ∧
    (2 : ℝ) ^ (N + D - 1) * objective D b (1 / 2) < (average N D b).eval 1 ∧
    0 < (average N D b).eval 1 := by
  have h2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hε : 0 < objective D b (1 / 2) / 2 := half_pos hobj
  obtain ⟨hc, hnz, h0, hsupp, herr⟩ := lemma26_assembled g hρ hδ hε hN
  exact ⟨hc, hnz, h0, hsupp, eval_one_lower_of_close h2 hobj herr⟩

/-- Positive-objective Lemma 26 with explicit polynomial degree bound
in `D, H, ρ⁻¹, δ⁻¹, (objective D b (1/2))⁻¹`. -/
theorem lemma26_positive_objective {D : ℕ} {b : ℕ → ℝ → ℝ} {H ρ δ : ℝ}
    (g : Grid D b H ρ δ) (hρ : 0 < ρ) (hδ : 0 < δ) (hobj : 0 < objective D b (1 / 2)) :
    ∃ N : ℕ,
      (N : ℝ) ≤ 2 + 2 * (D : ℝ) * ρ⁻¹ + 2 * H * ((D : ℝ) + (D : ℝ) ^ 2) * δ⁻¹ +
        H ^ 2 * (objective D b (1 / 2))⁻¹ ^ 2 ∧
      2 ≤ N ∧
      (∀ l, 0 ≤ (average N D b).coeff l) ∧
      average N D b ≠ 0 ∧
      (average N D b).coeff 0 = b 0 0 ∧
      (average N D b).support ⊆ range (N + D + 1) ∧
      (2 : ℝ) ^ (N + D - 1) * objective D b (1 / 2) < (average N D b).eval 1 ∧
      0 < (average N D b).eval 1 := by
  let ε := objective D b (1 / 2) / 2
  let N := cutoffN_general D H ρ δ ε
  have hbound := cutoffN_general_le (D := D) (ε := ε) g.control.nonneg hρ hδ
  have hsimp : (H * (2 * ε)⁻¹) ^ 2 = H ^ 2 * (objective D b (1 / 2))⁻¹ ^ 2 := by
    simp only [ε]
    ring
  rw [hsimp] at hbound
  obtain ⟨hc, hnz, h0, hsupp, hlow, hpos⟩ :=
    lemma26_positive_objective_from g hρ hδ hobj (le_refl N)
  exact ⟨N, hbound, le_max_left _ _, hc, hnz, h0, hsupp, hlow, hpos⟩

/-- Specialized positive-objective Lemma 26 for `δ = H⁻¹` (`0 < H`),
with explicit polynomial degree bound in `D, H, ρ⁻¹, (objective D b (1/2))⁻¹`. -/
theorem lemma26_positive_objective_specialized {D : ℕ} {b : ℕ → ℝ → ℝ} {H ρ : ℝ}
    (g : Grid D b H ρ H⁻¹) (hH : 0 < H) (hρ : 0 < ρ) (hobj : 0 < objective D b (1 / 2)) :
    ∃ N : ℕ,
      (N : ℝ) ≤ 2 + 2 * (D : ℝ) * ρ⁻¹ + H ^ 2 * ((D : ℝ) + (D : ℝ) ^ 2) +
        H ^ 2 * (objective D b (1 / 2))⁻¹ ^ 2 ∧
      2 ≤ N ∧
      (∀ l, 0 ≤ (average N D b).coeff l) ∧
      average N D b ≠ 0 ∧
      (average N D b).coeff 0 = b 0 0 ∧
      (average N D b).support ⊆ range (N + D + 1) ∧
      (2 : ℝ) ^ (N + D - 1) * objective D b (1 / 2) < (average N D b).eval 1 ∧
      0 < (average N D b).eval 1 := by
  let ε := objective D b (1 / 2) / 2
  let N := cutoffN D H ρ ε
  have hε : 0 < ε := half_pos hobj
  have hbound := cutoffN_le (D := D) (H := H) (ε := ε) hρ
  have hsimp : (H * (2 * ε)⁻¹) ^ 2 = H ^ 2 * (objective D b (1 / 2))⁻¹ ^ 2 := by
    simp only [ε]
    ring
  rw [hsimp] at hbound
  obtain ⟨hc, hnz, h0, hsupp, herr⟩ :=
    lemma26_assembled_specialized g hH hρ hε (le_refl N)
  have h2 : 2 ≤ N := le_max_left _ _
  obtain ⟨hlow, hpos⟩ := eval_one_lower_of_close h2 hobj herr
  exact ⟨N, hbound, h2, hc, hnz, h0, hsupp, hlow, hpos⟩

end
end SLC.Saturated.Averaging

namespace SLC.IntegerHull

open Separations Box

variable {n r b ρ m l : ℕ}

/-- Rational left-hand matrix `A` extracted from `Q : Rows m l`. -/
def ratA (Q : Rows m l) : Fin l → Fin m → ℚ := fun i j => (Q.A i j : ℚ)

/-- Rational right-hand matrix `B` extracted from `Q : Rows m l`. -/
def ratB (Q : Rows m l) : Fin l → Fin m → ℚ := fun i j => (Q.B i j : ℚ)

/-- Rational right-hand vector `c` extracted from `Q : Rows m l`. -/
def ratC (Q : Rows m l) : Fin l → ℚ := fun i => (Q.rhs i : ℚ)

/-- `Saturated.relation` on `(ratA Q, ratB Q, ratC Q)` coincides with `Separations.Over ℚ Q`. -/
theorem relation_eq_over (Q : Rows m l) :
    Saturated.relation (ratA Q) (ratB Q) (ratC Q) = Over ℚ Q := by
  funext x y
  rfl

/-- Bridge between positive-depth `Separations.Over ℚ Q` and `Saturated.FiniteDepth`. -/
theorem depth_exists_iff_finiteDepth (Q : Rows m l) :
    (∃ k : ℕ, Depth (Over ℚ Q) (k + 1)) ↔
      Saturated.FiniteDepth (ratA Q) (ratB Q) (ratC Q) := by
  rw [← relation_eq_over Q]
  constructor
  · rintro ⟨k, a, c, h⟩
    exact ⟨k + 1, a, c, h⟩
  · rintro ⟨d, a, c, h⟩
    refine ⟨d, a, c, fun x z e => ?_⟩
    obtain ⟨i, lt, v⟩ := h x z e
    exact ⟨i, Nat.lt_succ_of_lt lt, v⟩

/-- Bridge between positive-depth `RealDepth Q` and real `Saturated.FiniteDepth`. -/
theorem realDepth_exists_iff_finiteDepth (Q : Rows m l) :
    (∃ k : ℕ, RealDepth Q (k + 1)) ↔
      Saturated.FiniteDepth (fun i j => (ratA Q i j : ℝ))
        (fun i j => (ratB Q i j : ℝ)) (fun i => (ratC Q i : ℝ)) := by
  have hcast := Saturated.finiteDepth_cast (ratA Q) (ratB Q) (ratC Q)
  rw [← depth_exists_iff_finiteDepth Q] at hcast
  rw [← hcast]
  exact exists_congr fun k => (real_iff Q k).symm

private theorem hasDepth_iff_exists_integerRank (P : Rows n r) :
    Ranking.HasDepth P.Step ↔ ∃ k : ℕ, IntegerRank P.Step k := Iff.rfl

private theorem integerRank_to_aux {P : Rows n r} {I : Type} [Fintype I]
    {v : I → ZEdge n} (ok : ∀ i, valid P (v i)) {k : ℕ} (rank : IntegerRank P.Step k) :
    ∃ a c, Chain.Rank (K := ℚ) (Aux.edge P (fun i => liftPair (v i)) 1) (k + 1) a c := by
  apply (Aux.rank_iff _ _ _).mp
  exact ((rank_iff_hull P k).mp rank).mono fun _ _ e =>
    generated_in_hull (fun i => Conv.single (ok i)) e

private theorem saturated_run_accept_of_finiteDepth {m l : ℕ} (Q : Rows m l)
    (hfin : Saturated.FiniteDepth (ratA Q) (ratB Q) (ratC Q)) :
    ∃ k ≤ l,
      Saturated.Run (Rat.castHom ℝ) m true
        (ratA Q + ratB Q) (ratB Q) (ratC Q) k true ∧
      Saturated.FiniteDepth (ratA Q) (ratB Q) (ratC Q) ∧
      Saturated.FiniteDepth (fun i j => (ratA Q i j : ℝ))
        (fun i j => (ratB Q i j : ℝ)) (fun i => (ratC Q i : ℝ)) := by
  obtain ⟨k, hk, result, run, ok_rat, ok_real⟩ :=
    Saturated.theorem27_rat (ratA Q) (ratB Q) (ratC Q) true
  have hres : result = true := (ok_rat).mp hfin
  subst hres
  exact ⟨k, hk, run, hfin, ok_real.mpr rfl⟩

private theorem saturated_run_reject_of_not_finiteDepth {m l : ℕ} (Q : Rows m l)
    (hnfin : ¬ Saturated.FiniteDepth (ratA Q) (ratB Q) (ratC Q)) :
    ∃ k ≤ l,
      Saturated.Run (Rat.castHom ℝ) m true
        (ratA Q + ratB Q) (ratB Q) (ratC Q) k false := by
  obtain ⟨k, hk, result, run, ok_rat, _⟩ :=
    Saturated.theorem27_rat (ratA Q) (ratB Q) (ratC Q) true
  cases result with
  | false => exact ⟨k, hk, run⟩
  | true => exact (hnfin (ok_rat.mpr rfl)).elim

/-- Any support-elimination trace on `Q` simultaneously certifies both rational
and real finite depth of `Q` (when `result = true`) or absence of finite depth
over both `ℚ` and `ℝ` (when `result = false`). -/
theorem trace_certifies_depth {m l k : ℕ} {result : Bool} (Q : Rows m l)
    (run : Saturated.Run (Rat.castHom ℝ) m true
      (ratA Q + ratB Q) (ratB Q) (ratC Q) k result) :
    (result = true ↔ ∃ d : ℕ, Depth (Over ℚ Q) (d + 1)) ∧
    (result = true ↔ ∃ d : ℕ, RealDepth Q (d + 1)) := by
  have hrat : Saturated.FiniteDepth (ratA Q) (ratB Q) (ratC Q) ↔ result = true :=
    Saturated.test_run (Rat.castHom ℝ) (fun _ _ h => Rat.cast_lt.mpr h)
      Saturated.descends_rat run
  rw [← depth_exists_iff_finiteDepth Q] at hrat
  refine ⟨hrat.symm, hrat.symm.trans (exists_congr fun d => real_iff Q d)⟩

/-- Unconditional multi-way characterization of integer unrestricted depth
in Theorem 31, combining `Ranking.HasDepth`, `theorem31_rows`,
`theorem31_certificate`, `depth_exists_iff_finiteDepth`, and `Saturated.theorem27_rat`. -/
theorem theorem31_complete (P : Rows n r) (h : Height P (2 ^ b)) (hr : r < 2 ^ ρ) :
    (Ranking.HasDepth P.Step ↔
      ∃ (s : ℕ), s ≤ 2 * n + 1 ∧
        ∃ Q : Rows (n + s) (3 * s + r + 2),
          Height Q (2 ^ matrixExponent n b ρ) ∧
          (∀ k : ℕ, (IntegerRank P.Step k ↔ Depth (Over ℚ Q) (k + 1)) ∧
            (IntegerRank P.Step k ↔ RealDepth Q (k + 1))) ∧
          ∃ k ≤ 3 * (2 * n + 1) + r + 2,
            Saturated.Run (Rat.castHom ℝ) (n + s) true
              (ratA Q + ratB Q) (ratB Q) (ratC Q) k true ∧
            Saturated.FiniteDepth (ratA Q) (ratB Q) (ratC Q) ∧
            Saturated.FiniteDepth (fun i j => (ratA Q i j : ℝ))
              (fun i j => (ratB Q i j : ℝ)) (fun i => (ratC Q i : ℝ))) ∧
    (Ranking.HasDepth P.Step ↔
      ∀ (I : Type) [Fintype I] (v : I → ZEdge n),
        Fintype.card I ≤ 2 * n + 1 →
        (∀ i, valid P (v i) ∧ Fits (edgeBits n b ρ) (v i)) →
        ∃ Q : Rows (n + Fintype.card I) (3 * Fintype.card I + r + 2),
          Height Q (2 ^ matrixExponent n b ρ) ∧
          (∀ k : ℕ, Depth (Over ℚ Q) k ↔
            ∃ a c, Chain.Rank (K := ℚ) (Aux.edge P (fun i => liftPair (v i)) 1) k a c) ∧
          ∃ k ≤ 3 * (2 * n + 1) + r + 2,
            Saturated.Run (Rat.castHom ℝ) (n + Fintype.card I) true
              (ratA Q + ratB Q) (ratB Q) (ratC Q) k true ∧
            Saturated.FiniteDepth (ratA Q) (ratB Q) (ratC Q) ∧
            Saturated.FiniteDepth (fun i j => (ratA Q i j : ℝ))
              (fun i j => (ratB Q i j : ℝ)) (fun i => (ratC Q i : ℝ))) ∧
    (¬ Ranking.HasDepth P.Step ↔
      ∃ (I : Type) (_ : Fintype I) (v : I → ZEdge n),
        Fintype.card I ≤ 2 * n + 1 ∧
        (∀ i, valid P (v i) ∧ Fits (edgeBits n b ρ) (v i)) ∧
        ∃ Q : Rows (n + Fintype.card I) (3 * Fintype.card I + r + 2),
          Height Q (2 ^ matrixExponent n b ρ) ∧
          (∀ k : ℕ, Depth (Over ℚ Q) k ↔
            ∃ a c, Chain.Rank (K := ℚ) (Aux.edge P (fun i => liftPair (v i)) 1) k a c) ∧
          (∃ k ≤ 3 * (2 * n + 1) + r + 2,
            Saturated.Run (Rat.castHom ℝ) (n + Fintype.card I) true
              (ratA Q + ratB Q) (ratB Q) (ratC Q) k false) ∧
          (∀ k : ℕ, ¬ Depth (Over ℚ Q) (k + 1)) ∧
          (∀ k : ℕ, ¬ RealDepth Q (k + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hdep
      obtain ⟨k₀, rank⟩ := (hasDepth_iff_exists_integerRank P).mp hdep
      obtain ⟨s, hs, Q, hQ, eq⟩ := theorem31_rows P h hr
      have hfin : Saturated.FiniteDepth (ratA Q) (ratB Q) (ratC Q) :=
        (depth_exists_iff_finiteDepth Q).mp ⟨k₀, (eq k₀).1.mp rank⟩
      obtain ⟨k, hk, run, hrat, hreal⟩ := saturated_run_accept_of_finiteDepth Q hfin
      have hk' : k ≤ 3 * (2 * n + 1) + r + 2 := hk.trans (by omega)
      exact ⟨s, hs, Q, hQ, eq, k, hk', run, hrat, hreal⟩
    · rintro ⟨s, _, Q, _, eq, k, _, _, hrat, _⟩
      obtain ⟨k₀, hdep⟩ := (depth_exists_iff_finiteDepth Q).mpr hrat
      exact (hasDepth_iff_exists_integerRank P).mpr ⟨k₀, (eq k₀).1.mpr hdep⟩
  · constructor
    · intro hdep I inst v size ok
      obtain ⟨k₀, rank⟩ := (hasDepth_iff_exists_integerRank P).mp hdep
      obtain ⟨Q, hQ, eq⟩ := numbered P h v (fun i => (ok i).2)
      have haux := integerRank_to_aux (fun i => (ok i).1) rank
      have hfin : Saturated.FiniteDepth (ratA Q) (ratB Q) (ratC Q) :=
        (depth_exists_iff_finiteDepth Q).mp ⟨k₀, (eq (k₀ + 1)).mpr haux⟩
      obtain ⟨k, hk, run, hrat, hreal⟩ := saturated_run_accept_of_finiteDepth Q hfin
      have hk' : k ≤ 3 * (2 * n + 1) + r + 2 := hk.trans (by omega)
      exact ⟨Q, hQ, eq, k, hk', run, hrat, hreal⟩
    · intro hall
      by_contra hno
      obtain ⟨I, inst, v, size, ok, Q₀, _, eq₀, no⟩ := (theorem31_certificate P h hr).mp hno
      obtain ⟨Q, _, eq, _, _, _, hrat, _⟩ := hall I v size ok
      obtain ⟨k₀, hk₀⟩ := (depth_exists_iff_finiteDepth Q).mpr hrat
      exact no k₀ ((eq₀ (k₀ + 1)).mpr ((eq (k₀ + 1)).mp hk₀))
  · constructor
    · intro hno
      obtain ⟨I, inst, v, size, ok, Q, hQ, eq, no⟩ := (theorem31_certificate P h hr).mp hno
      have hnfin : ¬ Saturated.FiniteDepth (ratA Q) (ratB Q) (ratC Q) := by
        intro hfin
        obtain ⟨k₀, hk₀⟩ := (depth_exists_iff_finiteDepth Q).mpr hfin
        exact no k₀ hk₀
      obtain ⟨k, hk, run⟩ := saturated_run_reject_of_not_finiteDepth Q hnfin
      have hk' : k ≤ 3 * (2 * n + 1) + r + 2 := hk.trans (by omega)
      have noreal : ∀ d : ℕ, ¬ RealDepth Q (d + 1) :=
        fun d hd => no d ((real_iff Q d).mpr hd)
      exact ⟨I, inst, v, size, ok, Q, hQ, eq, ⟨k, hk', run⟩, no, noreal⟩
    · rintro ⟨I, inst, v, size, ok, Q, hQ, eq, _, no, _⟩
      exact (theorem31_certificate P h hr).mpr ⟨I, inst, v, size, ok, Q, hQ, eq, no⟩

end SLC.IntegerHull
