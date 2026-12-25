import SLC.Paper.SaturatedLemma
import SLC.Paper.DualMatrix

/-!
# The Bernstein change of variables for the polynomial certificates

Indices already enumerate the specified support, so exact support means
that none of the entries is the zero polynomial. The formula uses the
ordinary coefficients as the weights of the unscaled Bernstein monomials.
-/

namespace SLC.Saturated
open Matrix Polynomial Finset
noncomputable section

variable {n s d : ℕ} {F : Type} [Field F]

def bern (d : ℕ) (p : F[X]) : F[X] :=
  ∑ j ∈ p.support, C (p.coeff j) * X^j * (1-X)^(d-j)

theorem bern_eval {p : F[X]} (size : p.support ⊆ range (d+1))
    (t : F) (ne : 1 - t ≠ 0) :
    (bern d p).eval t = (1-t)^d * p.eval (t / (1-t)) := by
  rw [bern, eval_finsetSum, eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have le : j ≤ d := Nat.le_of_lt_succ (mem_range.mp (size hj))
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one, div_pow]
  rw [show (1-t)^d = (1-t)^j * (1-t)^(d-j) from
    by rw [← pow_add, Nat.add_sub_of_le le]]
  field_simp

theorem bern_initial {p : F[X]} (size : p.support ⊆ range (d+1)) :
    (bern d p).eval 0 = p.coeff 0 := by
  rw [bern_eval size 0 (by simp), coeff_zero_eq_eval_zero]
  simp

def pencil (A B : Fin s → Fin n → F) : Matrix (Fin n) (Fin s) F[X] :=
  Matrix.of fun i j => (1-X) * C (A j i) + X * C (B j i)

variable [LinearOrder F] [IsStrictOrderedRing F]
  {A B : Fin s → Fin n → F} {Y : Fin s → F[X]}

theorem bern_positive {p : F[X]} (nn : ∀ j, 0 ≤ p.coeff j) (nz : p ≠ 0)
    {t : F} (lo : 0 < t) (hi : t < 1) : 0 < (bern d p).eval t := by
  rw [bern, eval_finsetSum]
  apply Finset.sum_pos _ (Polynomial.support_nonempty.mpr nz)
  intro j hj
  have a := lt_of_le_of_ne (nn j) (Polynomial.mem_support_iff.mp hj).symm
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
  exact mul_pos (mul_pos a (pow_pos lo _)) (pow_pos (sub_pos.mpr hi) _)

theorem bern_kernel (cert : Dual.PolyKernel A B d Y) :
    pencil A B *ᵥ (fun i => bern d (Y i)) = 0 := by
  funext i
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioo_infinite (zero_lt_one : (0 : F) < 1)).mono
  intro t ht
  have ne := (sub_pos.mpr ht.2).ne'
  have eq := congrArg (Polynomial.eval (t / (1-t))) (cert.2.2 i)
  simp only [eval_finsetSum, eval_mul, eval_add, eval_C, eval_X, eval_zero] at eq
  show ((pencil A B *ᵥ fun i => bern d (Y i)) i).eval t = ((0 : Fin n → F[X]) i).eval t
  simp only [Matrix.mulVec, dotProduct, pencil, Matrix.of_apply, Pi.zero_apply]
  simp only [eval_finsetSum, eval_mul, eval_add, eval_C, eval_sub, eval_one,
    eval_X, eval_zero, fun j => bern_eval (cert.1 j) t ne]
  refine Eq.trans ?_ ((congrArg (fun y => ((1-t) * (1-t)^d) * y) eq).trans (mul_zero _))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

theorem bern_mid {p : F[X]} (size : p.support ⊆ range (d+1)) :
    (bern d p).eval (1/2) = (1/2)^d * Dual.atOne p := by
  have sub : (1 : F) - 1/2 = 1/2 := by ring
  have ne : (1 : F)/2 ≠ 0 := (by positivity : (0 : F) < 1/2).ne'
  rw [bern_eval size (1/2) (by rwa [sub]), sub, div_self ne, eval_eq_sum]
  simp [Dual.atOne]

end
end SLC.Saturated
