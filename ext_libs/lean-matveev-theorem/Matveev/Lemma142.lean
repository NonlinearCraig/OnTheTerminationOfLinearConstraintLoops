module

public import Matveev.Params
public import Matveev.DiscBound

/-!
# [M] Lemma 14.2: the discriminant is small

Blueprint M6c3a. **Lemma 14.2**: `(1/(2D)) ln|Δ(K)| ≤ 0.3ε₁G`.

By Lemma 14.1 (`masser_discr`), `(1/(2D)) ln|Δ(K)| ≤ ½ ln D + max_j A_j`. So it is
enough to show `½ ln D + a ≤ 0.3ε₁G` for `a ≤ Ωξ₀(n − 1)D ln(e^{n+3}D)`
(`lemma142_numeric`). That bound on `A_j` is (5.2) for the `n − 1` logarithms other than `ln α_j`.

[M] splits `0.3 = 0.25 + 0.05`: `0.25` for `max A_j` and `0.05` for `½ ln D`. The second part
does not literally hold when `D` is very large compared to `n`. The total does: with
`X = ξ₀(n)DΩ > 1/(4 + n + ln D)` (from (5.1)) and `0.3ε₁G = 0.15 X C₀W₀`, it reduces to the
polynomial inequality `½ℓ(4 + n + ℓ) + (n + 3 + ℓ)/3.1 ≤ 0.15(4.4n + 7 + 2ℓ)(2.25n + 13 + 2ℓ)`
in `ℓ = ln D`, where the `ℓ²` coefficients are `0.5 ≤ 0.6`.
-/

@[expose] public section

open Real NumberField Height

namespace Matveev

/-- `3.1 ξ₀(n − 1) ≤ ξ₀(n)` for `n ≥ 2`. -/
lemma xi0_pred_le (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    3.1 * xi0 (n - 1) κ ≤ xi0 n κ := by
  rcases Nat.lt_or_ge n 3 with h | h
  · obtain rfl : n = 2 := by omega
    rcases hκ with rfl | rfl <;> norm_num [xi0]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hκ0 : (0 : ℝ) < κ := by rcases hκ with rfl | rfl <;> norm_num
    simp only [Nat.add_sub_cancel, xi0, show m ≠ 0 by omega, show m ≠ 1 by omega,
      show m + 1 ≠ 0 by omega, show m + 1 ≠ 1 by omega, ↓reduceIte]
    push_cast
    have hm : (m : ℝ) ^ κ ≤ ((m : ℝ) + 1) ^ κ :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) κ
    calc 3.1 * (3.1 ^ m * (m : ℝ) ^ κ / κ) = 3.1 ^ (m + 1) * ((m : ℝ) ^ κ / κ) := by ring
      _ ≤ 3.1 ^ (m + 1) * (((m : ℝ) + 1) ^ κ / κ) := by gcongr
      _ = _ := by ring

namespace MData

variable {P : MData}

/-- The numerical core of **[M] Lemma 14.2**: `½ ln D + a ≤ 0.3ε₁G` for
`a ≤ Ωξ₀(n − 1)D ln(e^{n+3}D)`. -/
theorem Valid.lemma142_numeric (hP : P.Valid) {a : ℝ}
    (ha : a ≤ P.Ω * xi0 (P.n - 1) P.κ * P.D * log (exp ((P.n : ℝ) + 3) * P.D)) :
    log P.D / 2 + a ≤ 0.3 * P.e1 * P.G := by
  have hD0 : 0 < P.D := by linarith [hP.hD]
  have h51 := hP.h51
  rw [log_mul (exp_pos _).ne' hD0.ne', log_exp] at h51 ha
  have hC := hP.C0_ge
  have hW' : 2.25 * (P.n : ℝ) + 13 + 2 * log P.D ≤ W0 P.B P.D := by
    have := hP.h63; have := hP.logn; linarith
  have hl0 : 0 ≤ log P.D := hP.logD
  have hn := hP.n_ge
  have hξ0 := xi0_pos P.n P.κ hP.hκ
  have hpred := xi0_pred_le P.n P.κ hP.hn hP.hκ
  have hΩ := hP.hΩ
  set l := log P.D with hl
  set X := xi0 P.n P.κ * P.D * P.Ω with hX
  have hX0 : 0 < X := by positivity
  -- `X(4 + n + ℓ) > 1`, from (5.1)
  have hX1 : 1 < X * (4 + P.n + l) := by
    have hN := hP.N_ge
    have hN0 : (0 : ℝ) < P.N := by linarith
    have e : P.Ω * xi0 P.n P.κ * (P.D / P.N) * (4 + P.n + l) = X * (4 + P.n + l) / P.N := by
      rw [hX]; field_simp
    rw [e, lt_div_iff₀ hN0] at h51
    linarith
  -- `0.3ε₁G = 0.15 X C₀W₀`
  have hG : 0.3 * P.e1 * P.G = 0.15 * X * (C0 P.n P.D * W0 P.B P.D) := by
    rw [hP.G_eq]
    have h := hP.e1_mul_xi
    calc 0.3 * P.e1 * (C0 P.n P.D * W0 P.B P.D * P.xi * P.D * P.Ω)
        = 0.3 * (P.e1 * P.xi) * C0 P.n P.D * W0 P.B P.D * P.D * P.Ω := by ring
      _ = _ := by rw [h, hX]; ring
  -- `a ≤ X(n + 3 + ℓ)/3.1`
  have ha' : a ≤ X * (P.n + 3 + l) / 3.1 := by
    have hpos : 0 ≤ P.Ω * P.D * (P.n + 3 + l) := by positivity
    calc a ≤ P.Ω * xi0 (P.n - 1) P.κ * P.D * (P.n + 3 + l) := ha
      _ = xi0 (P.n - 1) P.κ * (P.Ω * P.D * (P.n + 3 + l)) := by ring
      _ ≤ (xi0 P.n P.κ / 3.1) * (P.Ω * P.D * (P.n + 3 + l)) := by
          gcongr; rw [le_div_iff₀ (by norm_num)]; linarith
      _ = _ := by rw [hX]; ring
  have hCW : (4.4 * (P.n : ℝ) + 7 + 2 * l) * (2.25 * P.n + 13 + 2 * l) ≤
      C0 P.n P.D * W0 P.B P.D := mul_le_mul hC hW' (by positivity) (by linarith)
  have hpoly : l / 2 * (4 + P.n + l) + (P.n + 3 + l) / 3.1 ≤
      0.15 * ((4.4 * (P.n : ℝ) + 7 + 2 * l) * (2.25 * P.n + 13 + 2 * l)) := by
    have h1 := mul_nonneg hl0 (by linarith : (0 : ℝ) ≤ P.n)
    have h2 := sq_nonneg l
    have h3 := sq_nonneg (P.n : ℝ)
    have e : (P.n + 3 + l) / 3.1 = (P.n + 3 + l) * (10 / 31) := by ring
    rw [e]
    nlinarith
  have hl2 : l / 2 ≤ l / 2 * (X * (4 + P.n + l)) :=
    le_mul_of_one_le_right (by positivity) hX1.le
  rw [hG]
  calc l / 2 + a ≤ l / 2 * (X * (4 + P.n + l)) + X * (P.n + 3 + l) / 3.1 := by linarith
    _ = X * (l / 2 * (4 + P.n + l) + (P.n + 3 + l) / 3.1) := by ring
    _ ≤ X * (0.15 * ((4.4 * (P.n : ℝ) + 7 + 2 * l) * (2.25 * P.n + 13 + 2 * l))) :=
        mul_le_mul_of_nonneg_left hpoly hX0.le
    _ ≤ X * (0.15 * (C0 P.n P.D * W0 P.B P.D)) := by gcongr
    _ = 0.15 * X * (C0 P.n P.D * W0 P.B P.D) := by ring

/-- **[M] Lemma 14.2**: `(1/(2D)) ln|Δ(K)| ≤ 0.3ε₁G`, given Lemma 14.1 (`DiscBound`, for example
`K = ℚ(α)`) and `D h(α_j) ≤ a ≤ Ωξ₀(n − 1)D ln(e^{n+3}D)`. -/
theorem Valid.lemma142 (hP : P.Valid) {K : Type*} [Field K] [NumberField K] {ι : Type*}
    [Fintype ι] (α : ι → K) (hdisc : DiscBound K α)
    (hD : P.D = Module.finrank ℚ K) {a : ℝ} (ha0 : 0 ≤ a) (ha : ∀ j, logHeight₁ (α j) ≤ a)
    (haB : a ≤ P.Ω * xi0 (P.n - 1) P.κ * P.D * log (exp ((P.n : ℝ) + 3) * P.D)) :
    log |(discr K : ℝ)| / (2 * P.D) ≤ 0.3 * P.e1 * P.G := by
  have hM := hdisc a ha0 ha
  rw [← hD] at hM
  have hN := hP.lemma142_numeric haB
  have hD0 : 0 < P.D := by linarith [hP.hD]
  rw [div_le_iff₀ (by positivity)]
  have : P.D * log P.D + 2 * (P.D - 1) * a ≤ 2 * P.D * (log P.D / 2 + a) := by nlinarith
  nlinarith

end MData

end Matveev
