import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A falling factorial formula for degree elevation

The univariate Pólya argument uses the homogenization at (t,1-t)
with ordinary powers replaced by falling powers of step h. At the mesh
h = 1/(n+d) these values are positive multiples of the coefficients in
(1+X)^n p. This file proves the identity including both boundary indices.
-/

namespace SLC.Saturated.Elevation
open Finset Polynomial
noncomputable section

def falling (t h : ℝ) (i : ℕ) := ∏ j ∈ range i, (t-j*h)

def form (p : ℝ[X]) (t h : ℝ) :=
  ∑ i ∈ range (p.natDegree+1), p.coeff i * falling t h i *
    falling (1-t) h (p.natDegree-i)

theorem falling_zero (t : ℝ) (i : ℕ) : falling t 0 i = t^i := by
  simp [falling]

theorem falling_mesh (k i : ℕ) (h : ℝ) :
    falling (k*h) h i = (k.descFactorial i : ℝ) * h^i := by
  induction i with
  | zero => simp [falling]
  | succ i ih =>
    rw [falling,prod_range_succ,← falling,ih,Nat.descFactorial_succ,Nat.cast_mul,pow_succ]
    by_cases le : i ≤ k
    · rw [Nat.cast_sub le]
      ring
    · rw [Nat.descFactorial_of_lt (not_le.mp le)]
      simp

theorem weight {n d k i : ℕ} (hi : i ≤ d) (hk : k ≤ n+d) :
    n.factorial * k.descFactorial i * (n+d-k).descFactorial (d-i) =
      (if i ≤ k then n.choose (k-i) else 0) * k.factorial * (n+d-k).factorial := by
  by_cases low : i ≤ k
  · rw [if_pos low]
    by_cases high : k-i ≤ n
    · calc
        _ = (n.choose (k-i) * (k-i).factorial * (n-(k-i)).factorial) *
            k.descFactorial i * (n+d-k).descFactorial (d-i) := by
              rw [Nat.choose_mul_factorial_mul_factorial high]
        _ = n.choose (k-i) * ((k-i).factorial * k.descFactorial i) *
            ((n+d-k-(d-i)).factorial * (n+d-k).descFactorial (d-i)) := by
              rw [show n+d-k-(d-i) = n-(k-i) by omega]
              ring
        _ = _ := by
          rw [Nat.factorial_mul_descFactorial low,Nat.factorial_mul_descFactorial (by omega)]
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp high),
        Nat.descFactorial_of_lt (show n+d-k < d-i by omega)]
      simp
  · rw [if_neg low,Nat.descFactorial_of_lt (not_le.mp low)]
    simp

theorem binomial (p : ℝ[X]) (n k : ℕ) :
    ((1+X)^n * p).coeff k =
      ∑ i ∈ range (p.natDegree+1),
        (if i ≤ k then (n.choose (k-i) : ℝ) else 0) * p.coeff i := by
  conv => lhs; rw [p.as_sum_range]
  rw [mul_sum,finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial,← mul_assoc,coeff_mul_X_pow',coeff_mul_C,coeff_one_add_X_pow]
  split <;> simp

theorem outside (p : ℝ[X]) (n k : ℕ) (h : n+p.natDegree < k) :
    ((1+X)^n * p).coeff k = 0 := by
  rw [binomial]
  apply sum_eq_zero
  intro i hi
  have le := mem_range.mp hi
  rw [Nat.choose_eq_zero_of_lt (show n < k-i by omega)]
  simp

theorem mesh (p : ℝ[X]) (n k : ℕ) (hk : k ≤ n+p.natDegree)
    (h : ℝ) (unit : ((n+p.natDegree : ℕ) : ℝ)*h = 1) :
    (n.factorial : ℝ) * form p (k*h) h =
    ((1+X)^n * p).coeff k * k.factorial * (n+p.natDegree-k).factorial * h^p.natDegree := by
  have other : 1 - (k : ℝ)*h = ((n+p.natDegree-k : ℕ) : ℝ)*h := by
    rw [Nat.cast_sub hk,sub_mul,unit]
  rw [form,other,binomial,mul_sum,sum_mul,sum_mul,sum_mul]
  apply sum_congr rfl
  intro i hi
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  have eq := congrArg (Nat.cast : ℕ → ℝ) (weight le hk)
  simp only [Nat.cast_mul,Nat.cast_ite,Nat.cast_zero] at eq
  rw [falling_mesh,falling_mesh]
  calc
    _ = ((n.factorial : ℝ) * (k.descFactorial i : ℝ) *
          ((n+p.natDegree-k).descFactorial (p.natDegree-i) : ℝ)) *
        p.coeff i * (h^i * h^(p.natDegree-i)) := by ring
    _ = _ := by rw [eq,← pow_add,Nat.add_sub_of_le le]; ring

end
end SLC.Saturated.Elevation
