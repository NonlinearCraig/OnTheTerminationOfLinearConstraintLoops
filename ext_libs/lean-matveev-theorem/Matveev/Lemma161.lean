module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# [M] Lemma 16.1 (16.2): the ratio `Q(z)/Q(ζ)` for an arithmetic progression

Blueprint M6c4a. Let `𝒳 = {c_k = (k − (X − 1)/2)δ : k < X}` be the symmetric arithmetic
progression with difference `δ > 0`, and `P(z) = ∏_k (z − c_k)`. If `z` is real,
`z₀ = max(|z|, ½δX)` and `|ζ| ≥ z₀`, then

`|P(z)| ≤ (z₀/|ζ|)^X |P(ζ)|`        (`norm_apP_le`).

Raised to the power `T + 1`, this is [M]'s (16.2), `|Q(z)/Q(ζ)| ≤ (z₀/|ζ|)^{|𝒳|(T+1)}`.
(16.3) is not needed, because we only interpolate functions with exact zeros (M6c4b). The proof
has three steps:
* `|P(w)| ≤ P(z₀)` for real `|w| ≤ z₀`. Shifting by `δ` does not decrease `|P|` on
  `w ≥ −δ/2`, and on the last step the bound holds factor by factor (`abs_apP_le`).
* `P(t)/t^X` is nondecreasing for `t ≥ ½δX`. Its square is `∏_k (1 − c_k²/t²)` (`apP_div_mono`).
* `|P(ζ)| ≥ P(|ζ|)`, since `|ζ² − c²| ≥ |ζ|² − c²` (`apP_le_norm`).
-/

@[expose] public section

open Finset

namespace Matveev

/-- The points `c_k = (k − (X − 1)/2)δ`. -/
noncomputable def apPt (X : ℕ) (δ : ℝ) (k : ℕ) : ℝ := ((k : ℝ) - ((X : ℝ) - 1) / 2) * δ

/-- `P(w) = ∏_{k<X} (w − c_k)` (real argument). -/
noncomputable def apP (X : ℕ) (δ w : ℝ) : ℝ := ∏ k ∈ range X, (w - apPt X δ k)

/-- `P(ζ) = ∏_{k<X} (ζ − c_k)` (complex argument). -/
noncomputable def apPc (X : ℕ) (δ : ℝ) (ζ : ℂ) : ℂ := ∏ k ∈ range X, (ζ - (apPt X δ k : ℂ))

lemma apPt_reflect (X : ℕ) (δ : ℝ) {k : ℕ} (hk : k < X) :
    apPt X δ (X - 1 - k) = -apPt X δ k := by
  unfold apPt
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; ring

lemma apPt_le_max (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : k < X) :
    apPt X δ k ≤ ((X : ℝ) - 1) / 2 * δ := by
  unfold apPt
  have : (k : ℝ) ≤ X - 1 := by
    have : (k : ℝ) + 1 ≤ X := by exact_mod_cast hk
    linarith
  nlinarith

/-- The product of the pairs: `P(w)P(−w)·(−1)^X = ∏_k (w² − c_k²)`, in the form
`∏_k (w − c_k) · ∏_k (w + c_k) = ∏_k (w² − c_k²)` with `∏_k (w + c_k) = ∏_k (w − c_k')`. -/
lemma prod_add_eq_apP (X : ℕ) (δ w : ℝ) :
    ∏ k ∈ range X, (w + apPt X δ k) = apP X δ w := by
  unfold apP
  rw [← prod_range_reflect (fun k ↦ w - apPt X δ k) X]
  refine prod_congr rfl fun k hk ↦ ?_
  rw [apPt_reflect X δ (mem_range.mp hk)]; ring

lemma apP_mul_apP_neg_sq (X : ℕ) (δ w : ℝ) :
    apP X δ w * apP X δ w = ∏ k ∈ range X, (w ^ 2 - apPt X δ k ^ 2) := by
  calc apP X δ w * apP X δ w = (∏ k ∈ range X, (w + apPt X δ k)) * apP X δ w := by
        rw [prod_add_eq_apP]
    _ = _ := by
      unfold apP
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun k _ ↦ ?_
      ring

/-- **Step 3**: `|P(ζ)| ≥ P(|ζ|)` when `|ζ| ≥ ½δX`. -/
lemma apP_le_norm (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {ζ : ℂ} (hζ : (X : ℝ) / 2 * δ ≤ ‖ζ‖) :
    apP X δ ‖ζ‖ ≤ ‖apPc X δ ζ‖ := by
  set t := ‖ζ‖
  have hpos : ∀ k ∈ range X, 0 ≤ t - apPt X δ k := fun k hk ↦ by
    have := apPt_le_max X hδ (mem_range.mp hk); nlinarith
  have hP0 : 0 ≤ apP X δ t := prod_nonneg hpos
  -- compare squares
  have hsq : apP X δ t * apP X δ t ≤ ‖apPc X δ ζ‖ * ‖apPc X δ ζ‖ := by
    rw [apP_mul_apP_neg_sq]
    have hc : ‖apPc X δ ζ‖ * ‖apPc X δ ζ‖ =
        ∏ k ∈ range X, ‖ζ ^ 2 - ((apPt X δ k : ℝ) : ℂ) ^ 2‖ := by
      have hrefl : ∏ k ∈ range X, ‖ζ + (apPt X δ k : ℂ)‖ = ‖apPc X δ ζ‖ := by
        unfold apPc
        rw [norm_prod, ← prod_range_reflect (fun k ↦ ‖ζ - (apPt X δ k : ℂ)‖) X]
        refine prod_congr rfl fun k hk ↦ ?_
        rw [apPt_reflect X δ (mem_range.mp hk)]; push_cast; ring_nf
      calc ‖apPc X δ ζ‖ * ‖apPc X δ ζ‖ =
          (∏ k ∈ range X, ‖ζ + (apPt X δ k : ℂ)‖) * ‖apPc X δ ζ‖ := by rw [hrefl]
        _ = _ := by
          unfold apPc
          rw [norm_prod, ← prod_mul_distrib]
          refine prod_congr rfl fun k _ ↦ ?_
          rw [← norm_mul]; congr 1; ring
    rw [hc]
    refine prod_le_prod₀ (fun k hk ↦ ?_) fun k hk ↦ ?_
    · have := apPt_le_max X hδ (mem_range.mp hk)
      have h2 : apPt X δ k ^ 2 ≤ t ^ 2 := by
        have h3 : -(((X : ℝ) - 1) / 2 * δ) ≤ apPt X δ k := by
          have := apPt_le_max X hδ (show X - 1 - k < X by have := mem_range.mp hk; omega)
          rw [apPt_reflect X δ (mem_range.mp hk)] at this; linarith
        nlinarith
      linarith
    · calc t ^ 2 - apPt X δ k ^ 2 = ‖ζ ^ 2‖ - ‖((apPt X δ k : ℝ) : ℂ) ^ 2‖ := by
            rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        _ ≤ ‖ζ ^ 2 - ((apPt X δ k : ℝ) : ℂ) ^ 2‖ := norm_sub_norm_le _ _
  exact (mul_self_le_mul_self_iff hP0 (norm_nonneg _)).mpr hsq


lemma apPt_succ (X : ℕ) (δ : ℝ) (k : ℕ) : apPt X δ (k + 1) = apPt X δ k + δ := by
  unfold apPt; push_cast; ring

lemma neg_le_apPt (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : k < X) :
    -(((X : ℝ) - 1) / 2 * δ) ≤ apPt X δ k := by
  have := apPt_le_max X hδ (show X - 1 - k < X by omega)
  rw [apPt_reflect X δ hk] at this; linarith

/-- `P(−w) = (−1)^X P(w)`, so `|P(−w)| = |P(w)|`. -/
lemma abs_apP_neg (X : ℕ) (δ w : ℝ) : |apP X δ (-w)| = |apP X δ w| := by
  have h : apP X δ (-w) = (-1) ^ X * ∏ k ∈ range X, (w + apPt X δ k) := by
    unfold apP
    rw [show (-1 : ℝ) ^ X = ∏ _k ∈ range X, (-1 : ℝ) by simp, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ ↦ ?_; ring
  rw [h, prod_add_eq_apP, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- **Step 2**: `P(t)/t^X` is nondecreasing on `t ≥ ½δX`. -/
lemma apP_div_mono (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {t₁ t₂ : ℝ} (h₁ : (X : ℝ) / 2 * δ ≤ t₁)
    (h₁₂ : t₁ ≤ t₂) : apP X δ t₁ * t₂ ^ X ≤ apP X δ t₂ * t₁ ^ X := by
  have hpos : ∀ t, (X : ℝ) / 2 * δ ≤ t → 0 ≤ apP X δ t := fun t ht ↦
    prod_nonneg fun k hk ↦ by have := apPt_le_max X hδ (mem_range.mp hk); nlinarith
  have ht₁ : 0 ≤ t₁ := le_trans (by positivity) h₁
  have h0₁ := hpos t₁ h₁
  have h0₂ := hpos t₂ (h₁.trans h₁₂)
  have hL : 0 ≤ apP X δ t₁ * t₂ ^ X := mul_nonneg h0₁ (pow_nonneg (ht₁.trans h₁₂) _)
  have hR : 0 ≤ apP X δ t₂ * t₁ ^ X := mul_nonneg h0₂ (pow_nonneg ht₁ _)
  refine (mul_self_le_mul_self_iff hL hR).mpr ?_
  have e : ∀ a b : ℝ, (apP X δ a * b ^ X) * (apP X δ a * b ^ X) =
      ∏ k ∈ range X, ((a ^ 2 - apPt X δ k ^ 2) * b ^ 2) := by
    intro a b
    rw [prod_mul_distrib, ← apP_mul_apP_neg_sq, prod_const, card_range]; ring
  rw [e, e]
  refine prod_le_prod₀ (fun k hk ↦ ?_) fun k hk ↦ ?_
  · have h1 := apPt_le_max X hδ (mem_range.mp hk)
    have h2 := neg_le_apPt X hδ (mem_range.mp hk)
    have : apPt X δ k ^ 2 ≤ t₁ ^ 2 := by nlinarith
    nlinarith
  · have : 0 ≤ apPt X δ k ^ 2 := sq_nonneg _
    have : t₁ ^ 2 ≤ t₂ ^ 2 := by nlinarith
    nlinarith

/-- One step of `δ` does not decrease `|P|` on `w ≥ −δ/2`. -/
lemma abs_apP_le_shift (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {w : ℝ} (hw : -(δ / 2) ≤ w) :
    |apP X δ w| ≤ |apP X δ (w + δ)| := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp [apP]
  obtain ⟨m, rfl⟩ : ∃ m, X = m + 1 := ⟨X - 1, by omega⟩
  set A := ∏ k ∈ range m, (w - apPt (m + 1) δ k)
  have h1 : apP (m + 1) δ w = A * (w - apPt (m + 1) δ m) := by
    unfold apP; rw [prod_range_succ]
  have h2 : apP (m + 1) δ (w + δ) = A * (w + δ - apPt (m + 1) δ 0) := by
    unfold apP; rw [prod_range_succ']
    congr 1
    refine prod_congr rfl fun k _ ↦ ?_
    rw [apPt_succ]; ring
  have hc : apPt (m + 1) δ 0 = -apPt (m + 1) δ m := by
    have := apPt_reflect (m + 1) δ (k := 0) (by omega)
    simp only [Nat.add_sub_cancel, Nat.sub_zero] at this
    linarith
  have hcm : 0 ≤ apPt (m + 1) δ m := by unfold apPt; push_cast; nlinarith
  rw [h1, h2, abs_mul, abs_mul, hc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_of_nonneg (by linarith : 0 ≤ w + δ - -apPt (m + 1) δ m)]
  rw [abs_le]; constructor <;> linarith

/-- The last step: `|P(w)| ≤ P(z₀)` for `c_max − δ/2 ≤ w ≤ z₀`, factor by factor. -/
lemma abs_apP_le_of_near (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {w z₀ : ℝ} (hz₀ : (X : ℝ) / 2 * δ ≤ z₀)
    (hw : ((X : ℝ) - 1) / 2 * δ - δ / 2 ≤ w) (hwz : w ≤ z₀) : |apP X δ w| ≤ apP X δ z₀ := by
  unfold apP
  rw [abs_prod]
  refine prod_le_prod₀ (fun k _ ↦ abs_nonneg _) fun k hk ↦ ?_
  have hk' := mem_range.mp hk
  rw [abs_le]
  constructor
  · -- `w − c_k ≥ −(z₀ − c_k)`
    have := apPt_le_max X hδ hk'
    linarith
  · linarith

/-- **Step 1**: `|P(w)| ≤ P(z₀)` for real `|w| ≤ z₀`, `z₀ ≥ ½δX`. -/
lemma abs_apP_le (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {w z₀ : ℝ} (hz₀ : (X : ℝ) / 2 * δ ≤ z₀)
    (hw : |w| ≤ z₀) : |apP X δ w| ≤ apP X δ z₀ := by
  -- the claim for `w ≥ −δ/2`, by induction on the number of steps
  have key : ∀ j : ℕ, ∀ w, z₀ - (j + 1) * δ < w → w ≤ z₀ → -(δ / 2) ≤ w →
      |apP X δ w| ≤ apP X δ z₀ := by
    intro j
    induction j with
    | zero =>
      intro w h1 h2 _
      exact abs_apP_le_of_near X hδ hz₀ (by push_cast at h1; nlinarith) h2
    | succ j ih =>
      intro w h1 h2 h3
      by_cases hw' : z₀ - ((j : ℝ) + 1) * δ < w
      · exact ih w hw' h2 h3
      · push Not at hw'
        refine (abs_apP_le_shift X hδ h3).trans (ih (w + δ) ?_ ?_ ?_)
        · push_cast at h1; linarith
        · nlinarith
        · linarith
  have hgen : ∀ w, -(δ / 2) ≤ w → w ≤ z₀ → |apP X δ w| ≤ apP X δ z₀ := by
    intro w h3 h2
    obtain ⟨j, hj⟩ := exists_nat_gt ((z₀ - w) / δ)
    refine key j w ?_ h2 h3
    rw [div_lt_iff₀ hδ] at hj
    nlinarith
  rcases le_or_gt (-(δ / 2)) w with h | h
  · exact hgen w h (le_of_abs_le hw)
  · rw [← abs_apP_neg]
    refine hgen (-w) (by linarith) ?_
    have := neg_abs_le w; linarith [abs_le.mp hw]

/-- **[M] Lemma 16.1 (16.2)**: for real `z`, `z₀ ≥ max(|z|, ½δX)` and `|ζ| ≥ z₀`,
`|P(z)| ≤ (z₀/|ζ|)^X |P(ζ)|`. -/
theorem norm_apP_le (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {z z₀ : ℝ} (hz : |z| ≤ z₀)
    (hz₀ : (X : ℝ) / 2 * δ ≤ z₀) {ζ : ℂ} (hζ : z₀ ≤ ‖ζ‖) (hz₀0 : 0 < z₀) :
    ‖apPc X δ (z : ℂ)‖ ≤ (z₀ / ‖ζ‖) ^ X * ‖apPc X δ ζ‖ := by
  have hreal : ‖apPc X δ (z : ℂ)‖ = |apP X δ z| := by
    unfold apPc apP
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast; rfl
  rw [hreal]
  have ht0 : 0 < ‖ζ‖ := lt_of_lt_of_le hz₀0 hζ
  have h1 := abs_apP_le X hδ hz₀ hz
  have h2 := apP_div_mono X hδ hz₀ hζ
  have h3 := apP_le_norm X hδ (hz₀.trans hζ)
  have hpz : (z₀ / ‖ζ‖) ^ X = z₀ ^ X / ‖ζ‖ ^ X := div_pow _ _ _
  rw [hpz]
  have hpow : 0 < ‖ζ‖ ^ X := pow_pos ht0 _
  calc |apP X δ z| ≤ apP X δ z₀ := h1
    _ ≤ z₀ ^ X / ‖ζ‖ ^ X * apP X δ ‖ζ‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpow]; linarith
    _ ≤ z₀ ^ X / ‖ζ‖ ^ X * ‖apPc X δ ζ‖ := by gcongr

end Matveev
