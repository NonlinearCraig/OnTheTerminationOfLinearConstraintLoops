import SLC.Paper.MarkovTestListDefs
import Mathlib.Tactic.FieldSimp

/-!
# Theorem 51. The finite list and bounded nonnegative coefficients

The last slot separates the two masses exactly in half. The first slots
then recover the desired vector with total coefficient at most J^k.
-/

namespace SLC.Markov
open Reachable Finset
noncomputable section

variable {k m r : ℕ} {K : Type} [Field K]
  (v : ℕ → Fin m → Fin r → K) (b : Fin r → K) (J : K)

/-- Each time block has m+2 entries. -/
abbrev ListIndex (k m : ℕ) := Fin (k+1) × (Fin m ⊕ Bool)
abbrev GuardIndex (k m : ℕ) := Fin (k+1) × Fin m

def guardMass (w : ListIndex k m → K) (i : GuardIndex k m) :=
  w (i.1, .inl i.2)

def extraMass (w : ListIndex k m → K) (tag : Bool) (j : Fin (k+1)) :=
  w (j, .inr tag)

private theorem decomp (w : ListIndex k m → K) :
    ∑ u, w u = ∑ i, guardMass w i + ∑ j, extraMass w true j + ∑ j, extraMass w false j := by
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_bool, sum_add_distrib,
    guardMass, extraMass, add_assoc]

private def scale (w : ListIndex k m → K) :=
  ∑ j, extraMass w true j * (J ^ j.val)⁻¹

private theorem last (w : ListIndex k m → K) :
    (∑ i, w i • orbitList v b J k i) (Fin.last r) =
      ∑ i, guardMass w i - ∑ j, extraMass w true j + ∑ j, extraMass w false j := by
  rw [Finset.sum_apply, decomp]
  simp only [guardMass, extraMass, orbitList, entry, Pi.smul_apply, smul_eq_mul, Fin.snoc_last,
    mul_one, mul_neg, sum_neg_distrib, sub_eq_add_neg]

private theorem head (w : ListIndex k m → K) (l : Fin r) :
    (∑ i, w i • orbitList v b J k i) l.castSucc =
      (∑ i, guardMass w i • v i.1.val i.2) l - scale J w * b l := by
  rw [Finset.sum_apply, decomp, Finset.sum_apply, scale, sum_mul]
  simp only [guardMass, extraMass, orbitList, entry, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc,
    Pi.neg_apply, Pi.zero_apply, mul_zero, mul_neg, sum_neg_distrib, sum_const_zero, add_zero,
    mul_assoc, sub_eq_add_neg]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Bounded dual coefficients for the original guard columns. -/
def BoundedWeights (k : ℕ) : Prop :=
  ∃ w : GuardIndex k m → K, (∀ i, 0 ≤ w i) ∧
    (∑ i, w i) ≤ J ^ k ∧ (∑ i, w i • v i.1.val i.2) = b

theorem split_mass (w : ListIndex k m → K) (hw : ∑ i, w i = 1)
    (zero : ∑ i, w i • orbitList v b J k i = 0) :
    ∑ j, extraMass w true j = 1 / 2 ∧
    ∑ i, guardMass w i + ∑ j, extraMass w false j = 1 / 2 := by
  rw [decomp] at hw
  have final := last v b J w
  rw [zero, Pi.zero_apply] at final
  constructor <;> linarith only [hw, final]

theorem weights_of_list (hJ : 1 ≤ J) (h : InHull (orbitList v b J k) 0) :
    BoundedWeights v b J k := by
  obtain ⟨w, hw, sw, zero⟩ := h
  obtain ⟨neg, pos⟩ := split_mass v b J w sw zero
  have Jpos := zero_lt_one.trans_le hJ
  have bound : 1 / 2 ≤ scale J w * J ^ k := by
    rw [← neg, scale, sum_mul]
    refine sum_le_sum fun j _ => ?_
    have le : J ^ j.val ≤ J ^ k :=
      pow_le_pow_right₀ hJ (Nat.le_of_lt_succ j.isLt)
    rw [mul_assoc]
    apply le_mul_of_one_le_right (hw _)
    rw [inv_mul_eq_div]
    exact (one_le_div (pow_pos Jpos _)).mpr le
  have strict : 0 < scale J w := by
    have mul := (by norm_num : (0 : K) < 1 / 2).trans_le bound
    exact pos_of_mul_pos_left mul (pow_pos Jpos _).le
  refine ⟨fun i => (scale J w)⁻¹ * guardMass w i,
    fun i => mul_nonneg (inv_pos.mpr strict).le (hw _), ?_, ?_⟩
  · rw [← mul_sum, inv_mul_le_iff₀ strict]
    have nn : 0 ≤ ∑ j, extraMass w false j := sum_nonneg fun j _ => hw _
    linarith only [pos, nn, bound]
  · funext l
    have h := head v b J w l
    rw [zero, Pi.zero_apply, eq_comm, sub_eq_zero] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    simp only [mul_assoc, ← mul_sum, h, inv_mul_cancel_left₀ strict.ne']

private def place (a : K) (w : GuardIndex k m → K) : ListIndex k m → K
  | (j, .inl i) => a * w (j, i)
  | (j, .inr true) => if j = Fin.last k then 1 / 2 else 0
  | (j, .inr false) => if j = Fin.last k then 1 / 2 - a * ∑ i, w i else 0

/-- Put the target half-mass at the last time and fill the slack with
the zero column. This construction includes an empty family of rows. -/
theorem list_of_weights (hJ : 1 ≤ J) (h : BoundedWeights v b J k) :
    InHull (orbitList v b J k) 0 := by
  obtain ⟨w, nn, sw, rep⟩ := h
  let a := (1 / 2 : K) * (J ^ k)⁻¹
  have jp : 0 < J ^ k := pow_pos (zero_lt_one.trans_le hJ) _
  have ap : 0 ≤ a := mul_nonneg (by norm_num) (inv_pos.mpr jp).le
  have le : 0 ≤ 1 / 2 - a * ∑ i, w i := by
    apply sub_nonneg.mpr
    exact (mul_le_mul_of_nonneg_left sw ap).trans_eq (by
      rw [show a = (1 / 2 : K) * (J ^ k)⁻¹ from rfl, mul_assoc, inv_mul_cancel₀ jp.ne', mul_one])
  have row : ∑ i, guardMass (place a w) i = a * ∑ i, w i := by
    rw [mul_sum]
    rfl
  have target : ∑ j, extraMass (place a w) true j = 1 / 2 := by
    simp [place, extraMass]
  have slack : ∑ j, extraMass (place a w) false j = 1 / 2 - a * ∑ i, w i := by
    simp [place, extraMass]
  have coeff : scale J (place a w) = a := by
    simp [scale, place, extraMass, ite_mul, a]
  refine ⟨place a w, ?_, ?_, ?_⟩
  · rintro ⟨j, i | (_ | _)⟩
    · exact mul_nonneg ap (nn _)
    · simp only [place]
      split
      · exact le
      · exact le_rfl
    · simp only [place]
      split <;> norm_num
  · rw [decomp, row, target, slack]
    ring
  · funext l
    refine Fin.lastCases ?_ (fun i => ?_) l
    · rw [last, row, target, slack, Pi.zero_apply]
      ring
    · rw [head, coeff, Pi.zero_apply, sub_eq_zero]
      have e := congrFun rep i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e ⊢
      rw [← e, mul_sum]
      exact sum_congr rfl fun j _ => mul_assoc a (w j) _

/-- Exact convex-hull criterion at the prescribed value of J. -/
theorem orbitList_iff (hJ : 1 ≤ J) :
    InHull (orbitList v b J k) 0 ↔ BoundedWeights v b J k :=
  ⟨weights_of_list v b J hJ, list_of_weights v b J hJ⟩

end
end SLC.Markov
