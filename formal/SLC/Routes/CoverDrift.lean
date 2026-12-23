import SLC.Paper.Isolation
import SLC.Paper.RationalLP
import SLC.Paper.SignsDensity

/-!
# A rational direction of escape

If a weak polyhedral transition relation has no rational fixed point,
a single rational functional grows by a uniform positive amount on
every edge, simultaneously over all ordered fields. This alternative
uses the infeasibility of the system obtained by identifying endpoints.
-/

namespace SLC.OrbitCover

open Isolation Finset

variable {d r : ℕ} (P : Rows d r)
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def diagonal (i : Fin r) (j : Fin d) : ℚ := P.A i j + (P.B i j : ℚ)

theorem fixed_test (x : Point ℚ d) :
    FE P x x ↔ ∀ i, (P.rhs i : ℚ) ≤ Chain.row (diagonal P i) x := by
  rw [matrix_iff]
  simp only [Chain.row_apply, diagonal, add_mul, sum_add_distrib]

/-- A decision procedure for rational fixed points, without any boundedness assumption. -/
def check : Bool := RationalLP.check d (diagonal P) (fun i => P.rhs i)

theorem check_iff : check P = true ↔ ∃ x : Point ℚ d, FE P x x := by
  simp only [check, RationalLP.check_iff, RationalLP.Feasible, fixed_test]

theorem lift_fixed {x : Point ℚ d} (hx : FE P x x) :
    FE P (fun j => (x j : K)) (fun j => (x j : K)) := by
  rw [matrix_iff] at hx ⊢
  intro i
  simpa only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using
    (Rat.cast_le (K := K)).mpr (hx i)

def value (p : Fin d → ℚ) (x : Point K d) : K := ∑ j, (p j : K) * x j

private def comb (w : Fin r → ℚ) (A : Fin r → Vec d) (j : Fin d) : ℚ :=
  ∑ i, w i * A i j

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem comb_value [CharZero K] (w : Fin r → ℚ) (A : Fin r → Vec d) (x : Point K d) :
    value (comb w A) x = ∑ i, (w i : K) * ∑ j, (A i j : K) * x j := by
  simp only [value,comb,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

private theorem separate (hn : ¬ ∃ x : Point ℚ d, FE P x x) :
    ∃ w : Fin r → ℚ, (∀ i, 0 ≤ w i) ∧ (∀ j, comb w P.A j = -comb w P.B j) ∧
      0 < ∑ i, w i * P.rhs i := by
  simp only [fixed_test] at hn
  obtain ⟨w,hw,cancel,pos⟩ := (Paper.farkas (fun i => Chain.row (diagonal P i))
    (fun i => (P.rhs i : ℚ))).mp hn
  refine ⟨w,hw,fun j => ?_,pos⟩
  let e (k : Fin d) : ℚ := if j = k then 1 else 0
  have hj (i : Fin r) : Chain.row (diagonal P i) e = diagonal P i j := by
    simp [Chain.row_apply,e,mul_ite]
  apply eq_neg_of_add_eq_zero_left
  simpa only [hj,diagonal,mul_add,sum_add_distrib,comb] using cancel e

/-- The same functional and lower bound work over both ℚ and ℝ. -/
theorem rational_drift (hn : ¬ ∃ x : Point ℚ d, FE P x x) :
    ∃ (p : Fin d → ℚ) (δ : ℚ), 0 < δ ∧
      ∀ {L : Type} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
        {x y : Point L d}, FE P x y → value p x + (δ : L) ≤ value p y := by
  obtain ⟨w,hw,cancel,pos⟩ := separate P hn
  refine ⟨comb w P.B, _,pos,?_⟩
  intro L _ _ _ x y h
  have neg : value (comb w P.A) x = -value (comb w P.B) x := by
    simp only [value,cancel,Rat.cast_neg,neg_mul,sum_neg_distrib]
  have h₁ : ((∑ i, w i * P.rhs i : ℚ) : L) ≤ value (comb w P.A) x + value (comb w P.B) y := by
    rw [comb_value,comb_value,← sum_add_distrib]
    simp only [Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,← mul_add]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ((matrix_iff P x y).mp h i) (Rat.cast_nonneg.mpr (hw i))
  rw [neg] at h₁
  exact (le_neg_add_iff_add_le.mp h₁)

end SLC.OrbitCover
