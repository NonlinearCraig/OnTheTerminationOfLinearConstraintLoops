import SLC.Paper.AffinePolyaAverageProduct

/-!
# Endpoint estimates for averaging

Falling-factorial ratios at level j decay at least geometrically from
level a. This controls the entire error in the endpoint power expansion,
including the coefficients before the first nonzero term.
-/

namespace SLC.Saturated.Averaging
open Finset
noncomputable section

def ratio (M l j : ℕ) : ℝ := (l.descFactorial j : ℝ) / M.descFactorial j

theorem ratio_nn (M l j : ℕ) : 0 ≤ ratio M l j := by unfold ratio; positivity

variable {M D l j a : ℕ} {c : ℕ → ℝ} {x : ℝ}

theorem ratio_step (hl : l ≤ M) (hj : j < M) :
    ratio M l (j+1) ≤ ratio M l j * ((l : ℝ)/M) := by
  by_cases le : j ≤ l
  · have p : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
    have q : 0 < (M : ℝ)-j := sub_pos.mpr (Nat.cast_lt.mpr hj)
    have low : ((l : ℝ)-j)/(M-j : ℝ) ≤ (l : ℝ)/M := by
      rw [div_le_div_iff₀ q p]
      linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hl)
        (Nat.cast_nonneg (α := ℝ) j)]
    apply le_trans _ (mul_le_mul_of_nonneg_left low (ratio_nn M l j))
    rw [ratio,ratio,Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_sub le,Nat.cast_sub hj.le,div_mul_div_comm]
    rw [mul_comm ((l : ℝ)-j),mul_comm ((M : ℝ)-j)]
  · rw [ratio,Nat.descFactorial_of_lt (show l < j+1 by omega),Nat.cast_zero,zero_div]
    exact mul_nonneg (ratio_nn M l j) (by positivity)

theorem ratio_decay (hl : l ≤ M) (hj : j ≤ M) (ha : a ≤ j)
    (hx : (l : ℝ)/M ≤ x) : ratio M l j ≤ ratio M l a * x^(j-a) := by
  have nn : 0 ≤ x := le_trans (by positivity) hx
  induction j,ha using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    apply (ratio_step hl hj).trans
    rw [Nat.succ_sub hi,pow_succ,← mul_assoc]
    exact mul_le_mul (ih (by omega)) hx (by positivity)
      (mul_nonneg (ratio_nn _ _ _) (pow_nonneg nn _))

/-- Multiplying the relative endpoint inequality by the positive
leading coefficient avoids division in the tail estimate. -/
structure Endpoint (D a : ℕ) (c : ℕ → ℝ) (x : ℝ) : Prop where
  degree : a ≤ D
  first : 0 < c a
  zero : ∀ j < a, c j = 0
  tail : (∑ j ∈ range (D+1) with a < j, |c j| * x^(j-a)) ≤ c a/2

theorem Endpoint.lower (h : Endpoint D a c x) (hd : D ≤ M) (hl : l ≤ M)
    (hx : (l : ℝ)/M ≤ x) :
    c a/2 * ratio M l a ≤ ∑ j ∈ range (D+1), c j * ratio M l j := by
  have bound := mul_le_mul_of_nonneg_right h.tail (ratio_nn M l a)
  rw [sum_filter] at bound
  have each (j) (hj : j ∈ range (D+1)) :
      (if j = a then c a * ratio M l a else 0) -
      (if a < j then |c j| * x^(j-a) else 0)*ratio M l a ≤ c j * ratio M l j := by
    rcases lt_trichotomy j a with lt|rfl|lt
    · simp [h.zero j lt,lt.ne,lt.not_gt]
    · simp
    · rw [if_neg lt.ne',if_pos lt]
      have up := ratio_decay hl ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hd) lt.le hx
      have ones := mul_le_mul_of_nonneg_left up (abs_nonneg (c j))
      have other := mul_le_mul_of_nonneg_right (neg_le_abs (c j)) (ratio_nn M l j)
      linarith only [ones,other]
  have total := sum_le_sum each
  rw [sum_sub_distrib,← sum_mul,sum_ite_eq',if_pos (mem_range.mpr (Nat.lt_succ_of_le h.degree))] at total
  linarith only [total,bound]

theorem Endpoint.nonneg (h : Endpoint D a c x) (hd : D ≤ M) (hl : l ≤ M)
    (hx : (l : ℝ)/M ≤ x) :
    0 ≤ ∑ j ∈ range (D+1), c j * ratio M l j :=
  (mul_nonneg (half_pos h.first).le (ratio_nn _ _ _)).trans (h.lower hd hl hx)

theorem Endpoint.positive (h : Endpoint D a c x) (hd : D ≤ M) (hl : l ≤ M)
    (hx : (l : ℝ)/M ≤ x) (ha : a ≤ l) :
    0 < ∑ j ∈ range (D+1), c j * ratio M l j := by
  have pos : 0 < ratio M l a := div_pos
    (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr ha))
    (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (ha.trans hl)))
  exact (mul_pos (half_pos h.first) pos).trans_le (h.lower hd hl hx)

theorem Endpoint.vanish (h : Endpoint D a c x) (M : ℕ) (ha : l < a) :
    (∑ j ∈ range (D+1), c j * ratio M l j) = 0 := by
  apply sum_eq_zero
  intro j _
  by_cases lt : j < a
  · rw [h.zero j lt,zero_mul]
  · rw [ratio,Nat.descFactorial_of_lt (show l < j by omega),Nat.cast_zero,zero_div,mul_zero]

end
end SLC.Saturated.Averaging
