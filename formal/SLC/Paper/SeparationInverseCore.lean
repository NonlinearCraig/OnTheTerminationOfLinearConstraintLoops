import SLC.Paper.SaturatedFamily

/-! # Inverse Bernstein substitution for the pencil in Theorem 24 -/

namespace SLC.Saturated
open Matrix Polynomial Finset
noncomputable section

namespace Inverse
variable {s n d : ℕ} {A B : Fin s → Fin n → ℝ} {p Z : Fin s → ℝ[X]}

theorem bounded (p : Fin s → ℝ[X]) : ∃ d : ℕ, ∀ i, (p i).support ⊆ range (d+1) := by
  let deg := fun i => (p i).natDegree
  refine ⟨univ.sup deg, fun i j hj => mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
  exact (le_natDegree_of_mem_supp j hj).trans (le_sup (f := deg) (mem_univ i))

/-- Clear the denominator of the substitution `t = z/(1+z)` at one
common degree for all coordinates. -/
def lift (d : ℕ) (q : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ q.support, C (q.coeff j) * X^j * (1+X)^(d-j)

theorem eval_lift {q : ℝ[X]} (size : q.support ⊆ range (d+1))
    (z : ℝ) (hz : 0 ≤ z) :
    (lift d q).eval z = (1+z)^d * q.eval (z / (1+z)) := by
  have ne : (1:ℝ) + z ≠ 0 := (by positivity : 0 < 1+z).ne'
  rw [lift, eval_finset_sum, eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have le : j ≤ d := Nat.le_of_lt_succ (mem_range.mp (size hj))
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one, div_pow]
  rw [show (1+z)^d = (1+z)^j * (1+z)^(d-j) from
    by rw [← pow_add, Nat.add_sub_of_le le]]
  field_simp

theorem kernel (sol : pencil A B *ᵥ p = 0)
    (ev : ∀ i z, 0 ≤ z → (Z i).eval z = (1+z)^d * (p i).eval (z / (1+z))) (j : Fin n) :
    (∑ i, (C (A i j) + X * C (B i j)) * Z i) = 0 := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).mono
  intro z hz
  have ne : 1 + z ≠ 0 := (add_pos one_pos hz.1).ne'
  have row (a b : ℝ) :
      a + z * b = (1+z) * ((1-z/(1+z)) * a + z/(1+z) * b) := by
    field_simp
    ring
  have eq := congrArg (Polynomial.eval (z / (1+z))) (congrFun sol j)
  change Polynomial.eval (z / (1+z))
    (∑ i, ((1-X) * C (A i j) + X * C (B i j)) * p i) = Polynomial.eval (z / (1+z)) 0 at eq
  simp only [eval_finset_sum, eval_mul, eval_add, eval_C, eval_X, eval_zero, eval_sub,
    eval_one] at eq
  simp only [eval_finset_sum, eval_mul, eval_add, eval_C, eval_X, eval_zero]
  refine Eq.trans ?_ ((congrArg (fun t => ((1+z) * (1+z)^d) * t) eq).trans (mul_zero _))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [row, ev i z hz.1.le]
  ring

theorem objective {c : Fin s → ℝ} {ranking : Bool}
    (obj : 0 < c ⬝ᵥ (fun i => (p i).eval (point ranking)))
    (ev : ∀ i z, 0 ≤ z → (Z i).eval z = (1+z)^d * (p i).eval (z / (1+z))) :
    0 < ∑ i, (if ranking then (Z i).coeff 0 else Dual.atOne (Z i)) * c i := by
  cases ranking with
  | true =>
    have eq (i) : (Z i).coeff 0 = (p i).eval (point true) := by
      rw [coeff_zero_eq_eval_zero, ev i 0 le_rfl]
      simp [point]
    simpa [eq, dotProduct, mul_comm] using obj
  | false =>
    have eq (i) : Dual.atOne (Z i) = (1+1:ℝ)^d * (p i).eval (point false) := by
      have at1 : Dual.atOne (Z i) = (Z i).eval 1 := by
        rw [eval_eq_sum]
        simp [Dual.atOne]
      rw [at1, ev i 1 zero_le_one]
      norm_num [point]
    have e : (∑ i, Dual.atOne (Z i) * c i) =
        (1+1:ℝ)^d * (c ⬝ᵥ (fun i => (p i).eval (point false))) := by
      simp only [dotProduct, Finset.mul_sum, eq]
      exact Finset.sum_congr rfl fun i _ => by ring
    simpa only [Bool.false_eq_true, ↓reduceIte, e] using
      (show 0 < (1+1:ℝ)^d * (c ⬝ᵥ (fun i => (p i).eval (point false))) from
        mul_pos (by positivity) obj)

end Inverse
end
end SLC.Saturated
