module

public import Matveev.FracLattice
public import Matveev.InterpDet
public import Matveev.MahlerBound
public import Matveev.MatveevConstants
public import Matveev.Multipowers
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The lower bound (5.1) of [M] for products of heights of independent logarithms

E. M. Matveev, *On the successive minima of the extended logarithmic height of algebraic numbers*,
Sb. Math. 190:3 (1999), 407–425 (`[M]`'s [5]), §§7–9. Let `N = [𝓜ₙ : ℤⁿ]`, `s = κ`, `δ = D/s` and `n ≥ 2`.

1. The part `|Σ w_j ℓ_j| ≤ Y` of the box `|w_j| ≤ 1/(2A_j)` has volume at least `(2Y/n)^s/ΠA_j`
   (`matveev1_lemma51`), so by Blichfeldt some translate of `𝓜ₙ` has at least `N (2Y/n)^s/ΠA_j` points in it.
2. They give distinct numbers of `K` (`FracLattice.eq_of_sum_eq`), and the interpolation determinant
   (`InterpDet.interp_det`) bounds their number `J`. With `Y = 2 exp(−(1 + n/(2s) + 1/s))` it gives
   `J − 1 ≤ D ln J + n/2 + s`, hence `J < 1.4 D (4 + n + ln D)` (`card_lt`).
3. Comparison of 1 and 2 gives (5.1): `ξ₀(n) (2Y/n)^s ≥ 1.4`.

[5] proves a sharper bound, with other parameters and a computer check, from the same three ingredients.
Two points:

* *Non-real logarithms at a real place.* (5.1) does not assume that the `ℓ_j` are real when `κ = 1`; then
  their imaginary parts lie in `πℤ`. We use the real parts in 1 and 2, and sort the points by the imaginary part
  of `Σ w_j ℓ_j`, which takes at most `⌊n/π⌋ + 1 ≤ n/2` values. `ξ₀(n)` has room for the factor.
* `n = 1`. The method is too weak for large `D` when `κ = 1`; instead (5.3) is applied to a small
  nonzero fractional power (`index_one`).
-/

@[expose] public section

open Finset Height MeasureTheory

namespace Matveev.IndexBound

section Numerics

lemma exp_half_le : Real.exp (1 / 2) ≤ 1.65 := by
  have h : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_natCast_mul]; norm_num
  have h1 := Real.exp_one_lt_d9
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

lemma growth (n : ℕ) : (1.878 : ℝ) ^ n * Real.exp ((n : ℝ) / 2) ≤ 3.1 ^ n := by
  have e : Real.exp ((n : ℝ) / 2) = Real.exp (1 / 2) ^ n := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [e, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  linarith [exp_half_le]

/-- `Y = 2 exp(−(1 + n/(2s) + 1/s))`. -/
noncomputable def Y (n s : ℕ) : ℝ := 2 * Real.exp (-(1 + (n : ℝ) / (2 * s) + 1 / s))

lemma Y_pos (n s : ℕ) : 0 < Y n s := by unfold Y; positivity

lemma Y_le_one (n s : ℕ) : Y n s ≤ 1 := by
  have h1 : Real.exp (-(1 + (n : ℝ) / (2 * s) + 1 / s)) ≤ Real.exp (-1) := by
    refine Real.exp_le_exp.mpr ?_
    have : (0 : ℝ) ≤ (n : ℝ) / (2 * s) + 1 / s := by positivity
    linarith
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
  unfold Y
  linarith

lemma pow_two_le {n : ℕ} (hn : 2 ≤ n) : (3.526884 : ℝ) ≤ 1.878 ^ n := by
  calc (3.526884 : ℝ) = 1.878 ^ 2 := by norm_num
    _ ≤ 1.878 ^ n := pow_le_pow_right₀ (by norm_num) hn

lemma pow_lin_le {n : ℕ} (hn : 2 ≤ n) : 1.7 * (n : ℝ) ≤ 1.878 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ]
    push_cast
    linarith

/-- `κ = 1`: `ξ₀(n) (2Y/n) ≥ 1.4 M` for `M ≤ n/2`. -/
lemma numeric_one {n : ℕ} (hn : 2 ≤ n) {M : ℝ} (hM : 2 * M ≤ n) :
    1.4 * M ≤ xi0 n 1 * (2 * Y n 1 / n) ^ 1 := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hY : Y n 1 = 2 * (Real.exp 1 ^ 2)⁻¹ * (Real.exp ((n : ℝ) / 2))⁻¹ := by
    unfold Y
    rw [← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  have hxi : xi0 n 1 = 3.1 ^ n * n := by
    unfold xi0
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  have e : xi0 n 1 * (2 * Y n 1 / n) ^ 1 =
      4 * (3.1 ^ n * (Real.exp ((n : ℝ) / 2))⁻¹) / Real.exp 1 ^ 2 := by
    rw [hxi, hY, pow_one]
    field_simp
    ring
  have hg : (1.878 : ℝ) ^ n ≤ 3.1 ^ n * (Real.exp ((n : ℝ) / 2))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact growth n
  have he : Real.exp 1 ^ 2 ≤ 7.4 := by
    have h1 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 : ℝ)]
  rw [e, le_div_iff₀ (by positivity)]
  have h1 := pow_lin_le hn
  have h2 : 1.4 * M * Real.exp 1 ^ 2 ≤ 0.7 * n * 7.4 := by
    have : 1.4 * M * Real.exp 1 ^ 2 ≤ 0.7 * n * Real.exp 1 ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact this.trans (mul_le_mul_of_nonneg_left he (by positivity))
  linarith

/-- `κ = 2`: `ξ₀(n) (2Y/n)² ≥ 1.4`. -/
lemma numeric_two {n : ℕ} (hn : 2 ≤ n) : 1.4 ≤ xi0 n 2 * (2 * Y n 2 / n) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hY : Y n 2 ^ 2 = 4 * (Real.exp 1 ^ 3)⁻¹ * (Real.exp ((n : ℝ) / 2))⁻¹ := by
    unfold Y
    rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_neg, mul_assoc,
      ← Real.exp_add]
    norm_num
    ring
  have hxi : xi0 n 2 = 3.1 ^ n * n ^ 2 / 2 := by
    unfold xi0
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  have e : xi0 n 2 * (2 * Y n 2 / n) ^ 2 =
      8 * (3.1 ^ n * (Real.exp ((n : ℝ) / 2))⁻¹) / Real.exp 1 ^ 3 := by
    rw [hxi, div_pow, mul_pow, hY]
    field_simp
    ring
  have hg : (1.878 : ℝ) ^ n ≤ 3.1 ^ n * (Real.exp ((n : ℝ) / 2))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact growth n
  have he : Real.exp 1 ^ 3 ≤ 20.1 := by
    have h1 := Real.exp_one_lt_d9.le
    calc Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le h1 3
      _ ≤ 20.1 := by norm_num
  rw [e, le_div_iff₀ (by positivity)]
  have h1 := pow_two_le hn
  linarith

/-- The conclusion from the interpolation determinant. -/
lemma numeric_final {D n s J : ℝ} (hD : 1 ≤ D) (hn : 0 ≤ n) (hs : s ≤ 2)
    (h : J - 1 ≤ D * Real.log J + n / 2 + s) : J < 1.4 * D * (4 + n + Real.log D) := by
  by_contra hcon
  push Not at hcon
  set T := 4 + n + Real.log D with hT
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD
  have hT4 : 4 ≤ T := by linarith
  have hB : 0 < 1.4 * D * T := by positivity
  have hJ : 0 < J := hB.trans_le hcon
  have h1 : Real.log J ≤ Real.log (1.4 * D * T) + (J / (1.4 * D * T) - 1) := by
    have := Real.log_le_sub_one_of_pos (div_pos hJ hB)
    rw [Real.log_div hJ.ne' hB.ne'] at this
    linarith
  have h2 : Real.log (1.4 * D * T) = Real.log 1.4 + Real.log D + Real.log T := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
  have h3 : Real.log 1.4 ≤ 0.4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.4 by norm_num)
    linarith
  have h4 : Real.log T ≤ 0.4 * T := by
    have h5 := Real.log_le_sub_one_of_pos (show 0 < T / 2.5 by positivity)
    rw [Real.log_div (by positivity) (by norm_num), show T / 2.5 = 0.4 * T by ring] at h5
    have h6 : Real.log 2.5 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    linarith
  have h7 : D * (J / (1.4 * D * T) - 1) ≤ J - 1.4 * D * T := by
    have e : D * (J / (1.4 * D * T) - 1) = (J - 1.4 * D * T) / (1.4 * T) := by
      field_simp
    rw [e]
    exact div_le_self (by linarith) (by linarith)
  have h8 : D * Real.log J ≤ D * (0.4 + (T - 4 - n) + 0.4 * T) + (J - 1.4 * D * T) := by
    have : D * Real.log J ≤ D * (Real.log (1.4 * D * T) + (J / (1.4 * D * T) - 1)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    rw [mul_add] at this
    have h9 : D * Real.log (1.4 * D * T) ≤ D * (0.4 + (T - 4 - n) + 0.4 * T) :=
      mul_le_mul_of_nonneg_left (by rw [h2]; linarith) (by linarith)
    linarith
  nlinarith

end Numerics

variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)

omit [NumberField K] in
lemma mult_eq_chi : (NumberField.InfinitePlace.mk σ).mult = chi σ := by
  have h : NumberField.InfinitePlace.IsReal (NumberField.InfinitePlace.mk σ) ↔
      ∀ x, (σ x).im = 0 := by
    rw [NumberField.InfinitePlace.isReal_mk_iff, NumberField.ComplexEmbedding.isReal_iff]
    constructor
    · intro h x
      exact Complex.conj_eq_iff_im.mp (RingHom.congr_fun h x)
    · intro h
      ext x
      exact Complex.conj_eq_iff_im.mpr (h x)
  unfold NumberField.InfinitePlace.mult chi
  by_cases hr : ∀ x, (σ x).im = 0
  · rw [ite_eq_left (h.mpr hr), ite_eq_left hr]
  · rw [ite_eq_right (fun hc ↦ hr (h.mp hc)), ite_eq_right hr]

variable {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)

/-- **The number of points** (step 2 of the module docstring). `z p` is `Σ p_j ℓ_j`, or its real part. -/
theorem card_lt (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (A : ι → ℝ) (hA0 : ∀ j, 0 < A j) (hA : ∀ j, logHeight₁ (α j) ≤ A j)
    (Q : Finset (ι → ℝ)) (v₀ : ι → ℝ) (hQ : ∀ p ∈ Q, p - v₀ ∈ fracMult σ α ℓ)
    (hbox : ∀ p ∈ Q, ∀ j, |p j| ≤ 1 / (2 * A j)) (z : (ι → ℝ) → ℂ) (w : ℂ)
    (hz : ∀ p ∈ Q, z p - w = ∑ j, ((p - v₀) j : ℂ) * ℓ j)
    (hY : ∀ p ∈ Q, ‖z p‖ ≤ Y (Fintype.card ι) (chi σ)) :
    (Q.card : ℝ) < 1.4 * Module.finrank ℚ K *
      (4 + Fintype.card ι + Real.log (Module.finrank ℚ K)) := by
  set D : ℝ := ((Module.finrank ℚ K : ℕ) : ℝ) with hD
  set n := Fintype.card ι with hn
  set s := chi σ with hs
  have hD1 : 1 ≤ D := Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := K))
  have hs12 : s = 1 ∨ s = 2 := chi_eq_one_or_two σ
  have hs0 : (0 : ℝ) < s := by rcases hs12 with h | h <;> rw [h] <;> norm_num
  have hs2 : (s : ℝ) ≤ 2 := by rcases hs12 with h | h <;> rw [h] <;> norm_num
  refine numeric_final hD1 (Nat.cast_nonneg n) hs2 ?_
  rcases Nat.eq_zero_or_pos Q.card with h0 | hJ
  · rw [h0]
    simp only [Nat.cast_zero, Real.log_zero, mul_zero]
    have : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
    linarith
  set J := Q.card with hJdef
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  set e : Fin J ≃ Q := Q.equivFin.symm with he
  set l : Fin J → ι → ℝ := fun i ↦ (e i).1 with hl
  have hlQ : ∀ i, l i ∈ Q := fun i ↦ (e i).2
  choose! g hg0 hgexp hglog using hQ
  have hγinj : Function.Injective fun i ↦ g (l i) := by
    intro i i' hii
    have hii' : g (l i) = g (l i') := hii
    have h1 : Complex.exp (z (l i) - w) = Complex.exp (z (l i') - w) := by
      rw [hz _ (hlQ i), hz _ (hlQ i'), hgexp _ (hlQ i), hgexp _ (hlQ i'), hii']
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
    have h2 : ‖(m : ℂ) * (2 * Real.pi * Complex.I)‖ ≤ 2 := by
      have e1 : (m : ℂ) * (2 * Real.pi * Complex.I) = z (l i) - z (l i') := by
        linear_combination -hm
      rw [e1]
      refine (norm_sub_le _ _).trans ?_
      have := hY _ (hlQ i)
      have := hY _ (hlQ i')
      have := Y_le_one n s
      linarith
    have h3 : ‖(m : ℂ) * (2 * Real.pi * Complex.I)‖ = |(m : ℝ)| * (2 * Real.pi) := by
      simp [abs_of_pos Real.pi_pos]
    have hm0 : m = 0 := by
      by_contra hne
      have h4 : (1 : ℝ) ≤ |(m : ℝ)| := by
        exact_mod_cast Int.one_le_abs hne
      rw [h3] at h2
      nlinarith [Real.pi_gt_three]
    rw [hm0, Int.cast_zero, zero_mul, add_zero, hz _ (hlQ i), hz _ (hlQ i')] at hm
    have h5 : ∑ j, (l i j : ℂ) * ℓ j = ∑ j, (l i' j : ℂ) * ℓ j := by
      simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib] at hm
      linear_combination hm
    have h6 : l i - l i' ∈ fracMult σ α ℓ := by
      have h7 : l i - v₀ ∈ fracMult σ α ℓ := ⟨_, hg0 _ (hlQ i), hgexp _ (hlQ i), hglog _ (hlQ i)⟩
      have h8 : l i' - v₀ ∈ fracMult σ α ℓ :=
        ⟨_, hg0 _ (hlQ i'), hgexp _ (hlQ i'), hglog _ (hlQ i')⟩
      have := (fracMult σ α ℓ).sub_mem h7 h8
      simpa using this
    have h9 := FracLattice.eq_of_sum_eq σ α ℓ hℓ hind h6 h5
    exact e.injective (Subtype.ext h9)
  set E : ℝ := 1 + (n : ℝ) / (2 * s) + 1 / s with hE
  have hE0 : 0 ≤ E := by positivity
  have hYE : Y n s * Real.exp E = 2 := by
    unfold Y
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h := InterpDet.interp_det σ α (FracLattice.ne_zero_of_exp σ α ℓ hℓ) (fun i ↦ g (l i))
    (fun i ↦ hg0 _ (hlQ i)) hγinj l v₀ (fun i v ↦ hglog _ (hlQ i) v) (fun k ↦ 1 / (2 * A k))
    (fun i k ↦ hbox _ (hlQ i) k) (fun i ↦ z (l i)) w
    (fun i ↦ by rw [hz _ (hlQ i)]; exact hgexp _ (hlQ i)) (fun i ↦ hY _ (hlQ i))
    (Real.one_le_exp hE0)
  rw [mult_eq_chi, Real.log_exp, hYE, ← hs, ← hD] at h
  have hsum : ∑ k, 1 / (2 * A k) * logHeight₁ (α k) ≤ (n : ℝ) / 2 := by
    calc ∑ k, 1 / (2 * A k) * logHeight₁ (α k) ≤ ∑ _k : ι, (1 / 2 : ℝ) := by
          refine sum_le_sum fun k _ ↦ ?_
          have hk := hA0 k
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
          linarith [hA k]
      _ = (n : ℝ) / 2 := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          ring
  have h1 : (J : ℝ) ^ 2 * ∑ k, 1 / (2 * A k) * logHeight₁ (α k) ≤ (J : ℝ) ^ 2 * (n / 2) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have hsE : s * E = s + n / 2 + 1 := by
    rw [hE]
    field_simp
  have h2 : 0 ≤ J * (D * Real.log J + n / 2 + s - (J - 1)) := by
    have e1 : J * (D * Real.log J + n / 2 + s - (J - 1)) =
        D * (J * Real.log J) + (J : ℝ) ^ 2 * (n / 2) + (s * J ^ 2 - J * (J - 1) * (s * E)) := by
      rw [hsE]; ring
    rw [e1]
    have e2 : (s : ℝ) * (2 * (J : ℝ) ^ 2 / 2 - J * (J - 1) * E) =
        s * J ^ 2 - J * (J - 1) * (s * E) := by ring
    rw [e2] at h
    linarith
  have h3 := nonneg_of_mul_nonneg_right h2 hJR
  linarith

/-- Points from Blichfeldt and the section of the box (step 1). -/
theorem exists_points (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (A : ι → ℝ) (hA0 : ∀ j, 0 < A j) (ℓ' : ι → ℂ) (hℓ' : ∀ j, ‖ℓ' j‖ ≤ A j)
    (hreal : chi σ = 1 → ∀ j, (ℓ' j).im = 0) (hn : 2 ≤ Fintype.card ι) :
    ∃ (v₀ : ι → ℝ) (P : Finset (ι → ℝ)),
      (∀ p ∈ P, ∀ j, |p j| ≤ 1 / (2 * A j)) ∧
      (∀ p ∈ P, ‖∑ j, (p j : ℂ) * ℓ' j‖ ≤ Y (Fintype.card ι) (chi σ)) ∧
      (∀ p ∈ P, p - v₀ ∈ fracMult σ α ℓ) ∧
      ((intLattice ι).relIndex (fracMult σ α ℓ) : ℝ) *
        ((2 * Y (Fintype.card ι) (chi σ) / Fintype.card ι) ^ chi σ / ∏ j, A j) ≤ P.card := by
  set n := Fintype.card ι with hndef
  set s := chi σ with hs
  set y := Y n s with hy
  have hy0 : 0 < y := Y_pos n s
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨v₀, P, hPS, hPΛ, hcard⟩ := blichfeldt_count (fracMult σ α ℓ)
    (intLattice_le_fracMult σ α ℓ hℓ) (FracLattice.relIndex_ne_zero σ α ℓ hℓ hind)
    (solidW0 ℓ' A 1 (1 / y)) (solidW0_measurable _ _ _ _) (solidW0_bounded _ _ _ _)
  refine ⟨v₀, P, fun p hp ↦ (hPS hp).1, fun p hp ↦ ?_, hPΛ, ?_⟩
  · have := (hPS hp).2
    rwa [one_div_one_div] at this
  · have hη : 2 / (Fintype.card ι : ℝ) ≤ 1 / y := by
      rw [← hndef, div_le_div_iff₀ (by linarith) hy0]
      have := Y_le_one n s
      linarith
    have hvol := matveev1_lemma51 ℓ' A hA0 hℓ' s (chi_eq_one_or_two σ) hreal zero_lt_one hη
    have h1 : ((intLattice ι).relIndex (fracMult σ α ℓ) : ENNReal) *
        ENNReal.ofReal (((Fintype.card ι : ℝ) / 2 * (1 / y))⁻¹ ^ s *
          (1 ^ Fintype.card ι / ∏ j, A j)) ≤ P.card := by
      refine le_trans ?_ hcard
      gcongr
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at h1
    refine le_of_eq_of_le ?_ h1
    have e : ((Fintype.card ι : ℝ) / 2 * (1 / y))⁻¹ = 2 * y / n := by
      rw [← hndef]
      field_simp
    rw [e, one_pow]
    ring

/-- The number of the imaginary parts. -/
lemma classes_le {n : ℕ} (hn : 2 ≤ n) : 2 * (⌊(n : ℝ) / Real.pi⌋₊ + 1) ≤ n := by
  have hn0 : (0 : ℝ) < n := by positivity
  have h1 : (⌊(n : ℝ) / Real.pi⌋₊ : ℝ) ≤ n / Real.pi := Nat.floor_le (by positivity)
  have h2 : (n : ℝ) / Real.pi < n / 3 := div_lt_div_of_pos_left hn0 (by norm_num) Real.pi_gt_three
  have h3 : 3 * ⌊(n : ℝ) / Real.pi⌋₊ < n := by
    have : (3 * ⌊(n : ℝ) / Real.pi⌋₊ : ℝ) < n := by linarith
    exact_mod_cast this
  omega

/-- The bound from the numbers of points in the classes. -/
lemma conclude (A : ι → ℝ) (hA0 : ∀ j, 0 < A j) {N n s M : ℕ} {D T X : ℝ} (hN : N ≠ 0) (hn : 2 ≤ n)
    (hD : 0 < D) (hT : 0 < T)
    (hnum : 1.4 * (M : ℝ) ≤ xi0 n s * (2 * Y n s / n) ^ s)
    (hP : (N : ℝ) * ((2 * Y n s / n) ^ s / ∏ j, A j) ≤ X)
    (hX : X < M * (1.4 * D * T)) :
    1 < (∏ j, A j) * xi0 n s * (D / N) * T := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hn0 : (0 : ℝ) < n := by positivity
  have hΩ : 0 < ∏ j, A j := prod_pos fun j _ ↦ hA0 j
  have hV : 0 < (2 * Y n s / n) ^ s := by
    have := Y_pos n s
    positivity
  have h1 : (N : ℝ) * ((2 * Y n s / n) ^ s / ∏ j, A j) < xi0 n s * (2 * Y n s / n) ^ s * (D * T) := by
    refine (hP.trans_lt hX).trans_le ?_
    have := mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ D * T)
    linarith
  rw [← mul_div_assoc, div_lt_iff₀ hΩ] at h1
  have h2 : (N : ℝ) < (∏ j, A j) * xi0 n s * D * T := by
    refine lt_of_mul_lt_mul_right (a := (2 * Y n s / n) ^ s) ?_ hV.le
    linarith
  have e : (∏ j, A j) * xi0 n s * (D / N) * T = (∏ j, A j) * xi0 n s * D * T / N := by ring
  rw [e, lt_div_iff₀ hN0, one_mul]
  exact h2

/-- (5.1) for `n ≥ 2`. -/
theorem index_ge_two (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j) (hn : 2 ≤ Fintype.card ι) :
    1 < (∏ j, A j) * xi0 (Fintype.card ι) (chi σ) *
        ((Module.finrank ℚ K : ℝ) / (intLattice ι).relIndex (fracMult σ α ℓ)) *
        (4 + Fintype.card ι + Real.log (Module.finrank ℚ K)) := by
  classical
  set D : ℝ := ((Module.finrank ℚ K : ℕ) : ℝ) with hD
  set n := Fintype.card ι with hndef
  set Λ := fracMult σ α ℓ with hΛ
  have hD1 : 1 ≤ D := Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := K))
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hT : 0 < 4 + n + Real.log D := by positivity
  have hA0 : ∀ j, 0 < A j := fun j ↦ (norm_pos_iff.mpr (hind.ne_zero j)).trans_le (hA j).2
  have hN := FracLattice.relIndex_ne_zero σ α ℓ hℓ hind
  rcases chi_eq_one_or_two σ with hs | hs
  · -- the real place
    have hreal : ∀ x, (σ x).im = 0 := by
      by_contra hcon
      unfold chi at hs
      rw [ite_eq_right hcon] at hs
      omega
    obtain ⟨v₀, P, hbox, hY, hPΛ, hcard⟩ := exists_points σ α ℓ hℓ hind A hA0
      (fun j ↦ ((ℓ j).re : ℂ)) (fun j ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (hA j).2) (fun _ j ↦ Complex.ofReal_im _) hn
    rw [← hndef, ← hΛ, hs] at hcard
    -- the imaginary parts
    set y : (ι → ℝ) → ℝ := fun p ↦ ∑ j, p j * (ℓ j).im with hy
    have hyn : ∀ p ∈ P, |y p| ≤ (n : ℝ) / 2 := by
      intro p hp
      calc |y p| ≤ ∑ j, |p j * (ℓ j).im| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : ι, (1 / 2 : ℝ) := by
            refine sum_le_sum fun j _ ↦ ?_
            have hj := hA0 j
            rw [abs_mul]
            calc |p j| * |(ℓ j).im| ≤ 1 / (2 * A j) * A j :=
                  mul_le_mul (hbox p hp j) ((Complex.abs_im_le_norm _).trans (hA j).2)
                    (abs_nonneg _) (by positivity)
              _ = 1 / 2 := by field_simp
        _ = (n : ℝ) / 2 := by
            rw [sum_const, card_univ, nsmul_eq_mul]
            ring
    have hydiff : ∀ p ∈ P, ∀ q ∈ P, ∃ m : ℤ, y p - y q = m * Real.pi := by
      intro p hp q hq
      obtain ⟨γ, -, he, -⟩ := Λ.sub_mem (hPΛ p hp) (hPΛ q hq)
      have him : (Complex.exp (∑ j, ((p - v₀ - (q - v₀)) j : ℂ) * ℓ j)).im = 0 := by
        rw [he]; exact hreal γ
      rw [Complex.exp_im] at him
      have h1 : Real.sin (∑ j, ((p - v₀ - (q - v₀)) j : ℂ) * ℓ j).im = 0 :=
        (mul_eq_zero.mp him).resolve_left (Real.exp_pos _).ne'
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h1
      refine ⟨m, ?_⟩
      rw [hm, hy]
      simp only [Complex.im_sum, Complex.im_ofReal_mul, ← sum_sub_distrib, Pi.sub_apply]
      exact sum_congr rfl fun j _ ↦ by ring
    rcases P.eq_empty_or_nonempty with rfl | hne
    · exfalso
      have h0 : 0 < ((intLattice ι).relIndex Λ : ℝ) * ((2 * Y n 1 / n) ^ 1 / ∏ j, A j) := by
        have h1 : (0 : ℝ) < (intLattice ι).relIndex Λ := by exact_mod_cast Nat.pos_of_ne_zero hN
        have h2 := Y_pos n 1
        have h3 : 0 < ∏ j, A j := prod_pos fun j _ ↦ hA0 j
        have h4 : (0 : ℝ) < n := by positivity
        positivity
      simp only [card_empty, Nat.cast_zero] at hcard
      linarith
    obtain ⟨p₀, hp₀, hmin⟩ := P.exists_min_image y hne
    set M := ⌊(n : ℝ) / Real.pi⌋₊ + 1 with hM
    set f : (ι → ℝ) → ℕ := fun p ↦ ⌊(y p - y p₀) / Real.pi⌋₊ with hf
    have hmaps : ∀ p ∈ P, f p ∈ range M := by
      intro p hp
      rw [mem_range, hM, Nat.lt_succ_iff]
      refine Nat.floor_le_floor (div_le_div_of_nonneg_right ?_ Real.pi_pos.le)
      have h1 := (abs_le.mp (hyn p hp)).2
      have h2 := (abs_le.mp (hyn p₀ hp₀)).1
      linarith
    have hfib : ∀ i ∈ range M, (((P.filter fun p ↦ f p = i).card : ℕ) : ℝ) <
        1.4 * D * (4 + n + Real.log D) := by
      intro i _
      rcases (P.filter fun p ↦ f p = i).eq_empty_or_nonempty with h0 | ⟨q, hq⟩
      · rw [h0]
        simp only [card_empty, Nat.cast_zero]
        positivity
      rw [mem_filter] at hq
      refine card_lt σ α ℓ hℓ hind A hA0 (fun j ↦ (hA j).1) _ v₀
        (fun p hp ↦ hPΛ p (mem_filter.mp hp).1) (fun p hp ↦ hbox p (mem_filter.mp hp).1)
        (fun p ↦ ∑ j, (p j : ℂ) * ((ℓ j).re : ℂ))
        (∑ j, (v₀ j : ℂ) * ℓ j - (y q : ℂ) * Complex.I) ?_
        (fun p hp ↦ hY p (mem_filter.mp hp).1)
      intro p hp
      rw [mem_filter] at hp
      have hyq : y p = y q := by
        obtain ⟨a, ha⟩ := hydiff p hp.1 p₀ hp₀
        obtain ⟨b, hb⟩ := hydiff q hq.1 p₀ hp₀
        have hfa : ∀ r ∈ P, ∀ c : ℤ, y r - y p₀ = c * Real.pi → ((f r : ℕ) : ℝ) = c := by
          intro r hr c hc
          have e1 : (y r - y p₀) / Real.pi = c := by
            rw [hc]
            exact mul_div_cancel_right₀ _ Real.pi_pos.ne'
          have hc0 : 0 ≤ c := by
            have : (0 : ℝ) ≤ c := by
              rw [← e1]
              exact div_nonneg (by linarith [hmin r hr]) Real.pi_pos.le
            exact_mod_cast this
          lift c to ℕ using hc0
          rw [hf]
          simp only [e1, Int.cast_natCast, Nat.floor_natCast]
        have h1 := hfa p hp.1 a ha
        have h2 := hfa q hq.1 b hb
        rw [hp.2] at h1
        rw [hq.2] at h2
        rw [← h1] at ha
        rw [← h2] at hb
        linarith
      have e1 : ∑ j, (p j : ℂ) * ℓ j =
          ∑ j, (p j : ℂ) * ((ℓ j).re : ℂ) + (y p : ℂ) * Complex.I := by
        rw [hy]
        push_cast
        rw [sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        conv_lhs => rw [← Complex.re_add_im (ℓ j)]
        ring
      simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
      rw [e1, hyq]
      ring
    have hsum : (P.card : ℝ) < M * (1.4 * D * (4 + n + Real.log D)) := by
      rw [card_eq_sum_card_fiberwise hmaps]
      push_cast
      calc ∑ i ∈ range M, (((P.filter fun p ↦ f p = i).card : ℕ) : ℝ)
          < ∑ _i ∈ range M, 1.4 * D * (4 + n + Real.log D) :=
            sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) hfib
        _ = M * (1.4 * D * (4 + n + Real.log D)) := by
            rw [sum_const, card_range, nsmul_eq_mul]
    rw [hs]
    refine conclude A hA0 hN hn (by linarith) hT (numeric_one hn ?_) hcard hsum
    exact_mod_cast classes_le hn
  · -- the complex place
    obtain ⟨v₀, P, hbox, hY, hPΛ, hcard⟩ := exists_points σ α ℓ hℓ hind A hA0 ℓ (fun j ↦ (hA j).2)
      (fun h ↦ by omega) hn
    have hlt := card_lt σ α ℓ hℓ hind A hA0 (fun j ↦ (hA j).1) P v₀ hPΛ hbox
      (fun p ↦ ∑ j, (p j : ℂ) * ℓ j) (∑ j, (v₀ j : ℂ) * ℓ j)
      (fun p _ ↦ by simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib]) hY
    rw [← hndef, ← hΛ, hs] at hcard
    rw [hs]
    refine conclude A hA0 (M := 1) hN hn (by linarith) hT ?_ hcard ?_
    · have := numeric_two hn
      simpa using this
    · simpa using hlt

/-- (5.1) for `n = 1`, from (5.3). -/
theorem index_one (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j) (hn : Fintype.card ι = 1) :
    1 < (∏ j, A j) * 1.5 *
        ((Module.finrank ℚ K : ℝ) / (intLattice ι).relIndex (fracMult σ α ℓ)) *
        (5 + Real.log (Module.finrank ℚ K)) := by
  set D : ℝ := ((Module.finrank ℚ K : ℕ) : ℝ) with hD
  set Λ := fracMult σ α ℓ with hΛ
  set N := (intLattice ι).relIndex Λ with hNdef
  have hD1 : 1 ≤ D := Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := K))
  set L := Real.log D with hLdef
  have hL : 0 ≤ L := Real.log_nonneg hD1
  have hN : N ≠ 0 := FracLattice.relIndex_ne_zero σ α ℓ hℓ hind
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  obtain ⟨k, hk⟩ := Fintype.card_eq_one_iff.mp hn
  have huniv : (univ : Finset ι) = {k} := by
    ext j
    simp [hk j]
  have hAk : 0 < A k := (norm_pos_iff.mpr (hind.ne_zero k)).trans_le (hA k).2
  -- two points of a translate in a short interval
  set t : ℝ := (3 + L) / ((1 + L) * N) with ht
  have ht0 : 0 < t := by positivity
  have hNt : 1 < N * t := by
    have e : N * t = (3 + L) / (1 + L) := by rw [ht]; field_simp
    rw [e, lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨v₀, P, hPS, hPΛ, hcard⟩ := blichfeldt_count Λ (intLattice_le_fracMult σ α ℓ hℓ) hN
    (Set.Icc (0 : ι → ℝ) fun _ ↦ t) measurableSet_Icc (Metric.isBounded_Icc _ _)
  have hcard2 : 1 < P.card := by
    rw [Real.volume_Icc_pi, huniv, prod_singleton, Pi.zero_apply, sub_zero, ← hNdef,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at hcard
    exact_mod_cast hNt.trans_le hcard
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hcard2
  have hl : p - q ∈ Λ := by
    have := Λ.sub_mem (hPΛ p hp) (hPΛ q hq)
    simpa using this
  set x : ℝ := (p - q) k with hx
  have hx0 : x ≠ 0 := by
    intro h
    refine hpq (funext fun j ↦ ?_)
    rw [hk j]
    exact sub_eq_zero.mp h
  have hxt : |x| ≤ t := by
    have h1 := hPS hp
    have h2 := hPS hq
    have h3 : 0 ≤ p k := h1.1 k
    have h4 : p k ≤ t := h1.2 k
    have h5 : 0 ≤ q k := h2.1 k
    have h6 : q k ≤ t := h2.2 k
    rw [hx, Pi.sub_apply, abs_le]
    constructor <;> linarith
  obtain ⟨γ, hγ0, he, hlog⟩ := hl
  rw [huniv, sum_singleton] at he
  have hh : logHeight₁ γ ≤ t * A k := by
    have h1 := FracLattice.logHeight_le α (FracLattice.ne_zero_of_exp σ α ℓ hℓ) hγ0 _ hlog
    rw [huniv, sum_singleton] at h1
    exact h1.trans (mul_le_mul hxt (hA k).1 (zero_le_logHeight₁ _) ht0.le)
  have hnorm : ‖(x : ℂ) * ℓ k‖ ≤ t * A k := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hxt (hA k).2 (norm_nonneg _) ht0.le
  have hne : (x : ℂ) * ℓ k ≠ 0 := mul_ne_zero (by exact_mod_cast hx0) (hind.ne_zero k)
  have h53 := MahlerBound.one_div_max_le σ γ ((x : ℂ) * ℓ k) he hne
  rw [← hD, Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp, ← hLdef] at h53
  have hmax : 0 < max (logHeight₁ γ) ‖(x : ℂ) * ℓ k‖ := lt_max_of_lt_right (norm_pos_iff.mpr hne)
  have h1 : 1 / (t * A k) ≤ 1.5 * D * (1 + L) :=
    (one_div_le_one_div_of_le hmax (max_le hh hnorm)).trans h53
  rw [div_le_iff₀ (by positivity)] at h1
  have e1 : 1.5 * D * (1 + L) * (t * A k) = 1.5 * D * (3 + L) * A k / N := by
    rw [ht]
    field_simp
  rw [e1, le_div_iff₀ hN0, one_mul] at h1
  rw [huniv, prod_singleton]
  have e2 : A k * 1.5 * (D / N) * (5 + L) = 1.5 * D * (5 + L) * A k / N := by ring
  rw [e2, lt_div_iff₀ hN0, one_mul]
  refine h1.trans_lt ?_
  have : 0 < D * A k := by positivity
  nlinarith

/-- **[M] (5.1).** -/
theorem index (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j) :
    (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0 ∧
      1 < (∏ j, A j) * xi0 (Fintype.card ι) (chi σ) *
        ((Module.finrank ℚ K : ℝ) / (intLattice ι).relIndex (fracMult σ α ℓ)) *
        Real.log (Real.exp (4 + Fintype.card ι) * (Module.finrank ℚ K : ℝ)) := by
  refine ⟨FracLattice.relIndex_ne_zero σ α ℓ hℓ hind, ?_⟩
  have hD1 : (1 : ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  rw [Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp]
  have hcases : Fintype.card ι = 0 ∨ Fintype.card ι = 1 ∨ 2 ≤ Fintype.card ι := by omega
  rcases hcases with h | h | h
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h
    have hN : (intLattice ι).relIndex (fracMult σ α ℓ) = 1 := by
      rw [AddSubgroup.relIndex_eq_one]
      intro l _ j
      exact isEmptyElim j
    have hxi : xi0 0 (chi σ) = 1 := by simp [xi0]
    rw [hN, h, hxi]
    simp only [univ_eq_empty, prod_empty, Nat.cast_one, Nat.cast_zero, div_one, one_mul, add_zero]
    nlinarith [Real.log_nonneg hD1]
  · have hxi : xi0 1 (chi σ) = 1.5 := by simp [xi0]
    have h1 := index_one σ α ℓ hℓ hind A hA h
    rw [h, hxi]
    convert h1 using 2
    norm_num
  · exact index_ge_two σ α ℓ hℓ hind A hA h

end Matveev.IndexBound
