import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# An adjugate recurrence for Theorem 52

Write q = det(I + XU) and B = adj(I + XU). Differentiating the determinant
one column at a time gives q' = tr(BU). Comparing coefficients in
B(I + XU) = qI gives the companion matrix recurrence. Both equations are
linear in the unknown coefficients and multiply them only by input entries
or small integers. The last coefficient of q is exactly det U.
-/

namespace SLC.Determinant

open Matrix Polynomial Finset

noncomputable section

variable {r : ℕ} (U : Matrix (Fin r) (Fin r) ℤ)

def pencil : Matrix (Fin r) (Fin r) ℤ[X] := 1 + (X : ℤ[X]) • U.map C

def q (t : ℕ) := (pencil U).det.coeff t

def B (t : ℕ) (i j : Fin r) := ((pencil U).adjugate i j).coeff t

private theorem pencil_entry (i j : Fin r) :
    pencil U i j = (if i = j then 1 else 0) + X * C (U i j) := by
  simp [pencil,Matrix.one_apply]

private theorem pencil_derivative (i j : Fin r) :
    derivative (pencil U i j) = C (U i j) := by
  rw [pencil_entry]
  split <;> simp

private theorem column_product (σ : Equiv.Perm (Fin r)) (j : Fin r) :
    (∏ i ∈ univ.erase j, pencil U (σ i) i) * derivative (pencil U (σ j) j) =
      ∏ i, ((pencil U).updateCol j (fun l => C (U l j))) (σ i) i := by
  rw [← prod_erase_mul _ _ (mem_univ j),updateCol_self,pencil_derivative]
  congr 1
  exact prod_congr rfl fun i hi => (Matrix.updateCol_ne (mem_erase.mp hi).1).symm

theorem determinant_derivative :
    derivative (pencil U).det =
      ∑ j, ∑ i, (pencil U).adjugate j i * C (U i j) := by
  have e (j : Fin r) :
      (∑ i, (pencil U).adjugate j i * C (U i j)) =
        ((pencil U).updateCol j (fun i => C (U i j))).det := by
    rw [← cramer_apply,cramer_eq_adjugate_mulVec]
    rfl
  simp only [e,Matrix.det_apply',map_sum,derivative_intCast_mul,derivative_prod_finset,
    Finset.mul_sum,column_product]
  rw [sum_comm]

theorem q_step (t : ℕ) :
    ((t : ℤ)+1) * q U (t+1) = ∑ j, ∑ i, U i j * B U t j i := by
  have h := congrArg (fun f : ℤ[X] => f.coeff t) (determinant_derivative U)
  simp only [coeff_derivative,finset_sum_coeff,coeff_mul_C] at h
  rw [mul_comm]
  simpa only [q,B,mul_comm] using h

private theorem matrix_id (i j : Fin r) :
    (pencil U).adjugate i j + X * (∑ l, (pencil U).adjugate i l * C (U l j)) =
      if i = j then (pencil U).det else 0 := by
  have h := congrArg (fun A : Matrix (Fin r) (Fin r) ℤ[X] => A i j) (adjugate_mul (pencil U))
  have m : (pencil U).adjugate * pencil U = (pencil U).adjugate +
      (X : ℤ[X]) • ((pencil U).adjugate * U.map C) := by
    rw [show pencil U = 1 + (X : ℤ[X]) • U.map C from rfl,mul_add,Matrix.mul_one,Matrix.mul_smul]
  rw [m] at h
  simpa [Matrix.mul_apply,Matrix.one_apply,mul_ite] using h

theorem q_zero : q U 0 = 1 := by
  rw [q,coeff_zero_eq_eval_zero,← coe_evalRingHom, RingHom.map_det]
  have eq : (evalRingHom (0 : ℤ)).mapMatrix (pencil U) = 1 := by
    ext a b
    simp [pencil_entry,Matrix.one_apply,apply_ite]
  rw [eq,det_one]

theorem B_zero (i j : Fin r) : B U 0 i j = if i = j then 1 else 0 := by
  have h := congrArg (fun f : ℤ[X] => f.coeff 0) (matrix_id U i j)
  by_cases e : i = j
  · rw [if_pos e]
    have cp : (pencil U).det.coeff 0 = 1 := q_zero U
    simpa [B,e,cp] using h
  · simpa [B,e] using h

theorem B_step (t : ℕ) (i j : Fin r) :
    B U (t+1) i j + (∑ l, U l j * B U t i l) =
      if i = j then q U (t+1) else 0 := by
  have h := congrArg (fun f : ℤ[X] => f.coeff (t+1)) (matrix_id U i j)
  simpa only [q,B,coeff_add,coeff_X_mul,finset_sum_coeff,coeff_mul_C,
    apply_ite (fun f : ℤ[X] => f.coeff (t+1)),coeff_zero,mul_comm] using h

theorem q_last : q U r = U.det := by
  have top (σ : Equiv.Perm (Fin r)) :
      (∏ i, pencil U (σ i) i).coeff r = ∏ i, U (σ i) i := by
    have degree (i : Fin r) (_ : i ∈ univ) : (pencil U (σ i) i).natDegree ≤ 1 := by
      rw [pencil_entry]
      apply natDegree_add_le_of_degree_le
      · split <;> simp
      · exact (natDegree_mul_le).trans (by simp)
    have h := coeff_prod_of_natDegree_le (s := univ) (fun i => pencil U (σ i) i) 1 degree
    simp only [card_univ,Fintype.card_fin,mul_one] at h
    rw [h]
    refine prod_congr rfl fun i _ => ?_
    rw [pencil_entry]
    split <;> simp [coeff_one]
  simp only [q,Matrix.det_apply',finset_sum_coeff,coeff_intCast_mul,top,Int.cast_id]

end
end SLC.Determinant
