import SLC.Paper.RegularSigns65
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# From the finite-difference degree bound to ordinary real polynomials

The Newton basis has the difference recurrence Bₖ₊₁(t+1) − Bₖ₊₁(t)
= Bₖ(t). This identifies the degree bound in Windows.lemma65 with
the standard polynomial degree bound.
-/

open Polynomial

namespace SLC.RegularSigns.Polynomial
open Finset
noncomputable section

def basis : ℕ → ℝ[X]
  | 0 => 1
  | k+1 => C ((k:ℝ)+1)⁻¹ * ((X - C (k:ℝ)) * basis k)

private theorem basis_deg (k : ℕ) : (basis k).natDegree ≤ k := by
  induction k with
  | zero => simp [basis]
  | succ k ih =>
    rw [basis]
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    rw [natDegree_X_sub_C]
    omega

private theorem at_zero (k : ℕ) : (basis (k+1)).eval 0 = 0 := by
  induction k with
  | zero => simp [basis]
  | succ k ih =>
    rw [basis,eval_mul,eval_mul,ih,mul_zero,mul_zero]

private theorem rec_eval (k : ℕ) (z : ℝ) :
    ((k:ℝ)+1) * (basis (k+1)).eval z = (z-k) * (basis k).eval z := by
  have h : 0 < (k:ℝ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  rw [basis,eval_mul,eval_C,eval_mul,eval_sub,eval_X,eval_C,← mul_assoc,
    mul_inv_cancel₀ h.ne',one_mul]

private theorem pascal (k : ℕ) (z : ℝ) :
    (basis (k+1)).eval (z+1) = (basis (k+1)).eval z + (basis k).eval z := by
  induction k with
  | zero => simp [basis]
  | succ k ih =>
    have pos : 0 < ((k+1:ℕ):ℝ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    apply (mul_left_cancel₀ pos.ne')
    rw [mul_add _ ((basis (k+1+1)).eval z),rec_eval,rec_eval,ih,Nat.cast_succ]
    linarith only [rec_eval k z]

private theorem representation {D : ℕ} {u : ℕ → ℝ} (h : Degree D u) :
    ∃ a : ℕ → ℝ, ∀ n : ℕ, u n = ∑ i ∈ range (D+1), a i * (basis i).eval (n : ℝ) := by
  induction D generalizing u with
  | zero =>
    refine ⟨fun _ => u 0,fun n => ?_⟩
    have hd : diff 1 u = 0 := h
    have eq : u n = u 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have d : u (n+1) - 1*u n = 0 := congrFun hd n
        rw [sub_eq_zero.mp d,one_mul,ih]
    simpa [basis] using eq
  | succ D ih =>
    have hd : Degree D (diff 1 u) := by
      rw [Degree,Function.iterate_succ_apply] at h
      exact h
    obtain ⟨a,ha⟩ := ih hd
    let b (i : ℕ) : ℝ := Nat.casesOn i (u 0) a
    refine ⟨b,fun n => ?_⟩
    rw [sum_range_succ']
    simp only [show b 0 = u 0 from rfl,show ∀ i, b (i+1) = a i from fun _ => rfl,
      show basis 0 = 1 from rfl,eval_one,mul_one]
    induction n with
    | zero => simp only [Nat.cast_zero,at_zero,mul_zero,sum_const_zero,zero_add]
    | succ n ih =>
      simp only [Nat.cast_succ,pascal,mul_add,sum_add_distrib]
      have hd := ha n
      rw [diff,one_mul] at hd
      linarith only [hd,ih]

/-- Ordinary power-basis polynomial form of the degree conclusion. -/
theorem Degree.real_polynomial {D : ℕ} {u : ℕ → ℝ} (h : Degree D u) :
    ∃ p : ℝ[X], p.natDegree ≤ D ∧ ∀ n : ℕ, u n = p.eval (n : ℝ) := by
  obtain ⟨a,ha⟩ := representation h
  refine ⟨∑ i ∈ range (D+1), C (a i) * basis i,?_,fun n => ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_C_mul_le _ _).trans ((basis_deg i).trans (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [eval_finset_sum]
  simpa only [eval_mul,eval_C] using ha n

end
end SLC.RegularSigns.Polynomial
