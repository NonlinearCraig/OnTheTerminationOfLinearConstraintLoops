import SLC.Paper.UniformBits
import Mathlib.Algebra.Polynomial.Derivative

/-! Integer polynomial estimates for a fixed square basis, with an
arbitrary polynomial test row and right hand side. These apply to both
the objective and the unused feasibility equations of Lemma 25. -/

namespace SLC.Uniform
open Matrix Polynomial Finset
noncomputable section

variable {r s d e H B : ℕ} {p q : ℤ[X]}

structure Size (p : ℤ[X]) (d H : ℕ) : Prop where
  degree : p.natDegree ≤ d
  height : Height p H

theorem Size.mono (hp : Size p d H) (dd : d ≤ e) (hh : H ≤ B) : Size p e B :=
  ⟨hp.degree.trans dd,hp.height.mono hh⟩

theorem Size.zero (d H : ℕ) : Size 0 d H :=
  ⟨by simp,fun k => by simp⟩

theorem Size.one (d : ℕ) (hh : 1 ≤ H) : Size 1 d H := by
  refine ⟨by simp,fun k => ?_⟩
  rw [coeff_one]
  split
  · rw [abs_one]; exact_mod_cast hh
  · simp

theorem Size.C {a : ℤ} (d : ℕ) (ha : |a| ≤ (H : ℤ)) : Size (C a) d H := by
  refine ⟨by simp,fun k => ?_⟩
  rw [coeff_C]
  split
  · exact ha
  · simp

theorem Size.mul (hp : Size p d H) (hq : Size q e B) : Size (p*q) (d+e) ((d+1)*H*B) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add hp.degree hq.degree), hp.height.mul hq.height hp.degree⟩

theorem Size.sub (hp : Size p d H) (hq : Size q d B) : Size (p-q) d (H+B) :=
  ⟨(natDegree_sub_le _ _).trans (max_le hp.degree hq.degree), hp.height.sub hq.height⟩

theorem Size.derivative (hp : Size p d H) : Size p.derivative d (H*d) := by
  refine ⟨(natDegree_derivative_le p).trans ((Nat.sub_le _ _).trans hp.degree),fun k => ?_⟩
  rw [coeff_derivative]
  by_cases h : k+1 ≤ d
  · rw [abs_mul,Nat.cast_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ k+1)]
    exact mul_le_mul (hp.height _) (by exact_mod_cast h) (by positivity) (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt (hp.degree.trans_lt (lt_of_not_ge h))]
    simp
    positivity

theorem size_sum {p : Fin r → ℤ[X]} (hp : ∀ i, Size (p i) d H) :
    Size (∑ i, p i) d (r*H) := by
  refine ⟨?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    exact fun i _ => (hp i).degree
  · simpa using (sum_height (u := univ) (fun i _ => (hp i).height))

theorem size_dot {u v : Fin r → ℤ[X]} (hu : ∀ i, Size (u i) d H)
    (hv : ∀ i, Size (v i) e B) : Size (u ⬝ᵥ v) (d+e) (r*((d+1)*H*B)) :=
  size_sum fun i => (hu i).mul (hv i)

theorem size_det {A : Matrix (Fin r) (Fin r) ℤ[X]}
    (ha : ∀ i j, Size (A i j) d H) : Size A.det (r*d) (detHeight r d H) := by
  have da : Degrees A d := fun i j => (ha i j).degree
  have hh : Heights A H := fun i j => (ha i j).height
  exact ⟨da.det,hh.det da⟩

variable {A : Matrix (Fin r) (Fin r) ℤ[X]} {b u : Fin r → ℤ[X]} {z : ℤ[X]}

theorem size_cramer (ha : ∀ i j, Size (A i j) d H) (hb : ∀ i, Size (b i) d H)
    (j : Fin r) : Size (A.cramer b j) (r*d) (detHeight r d H) := by
  rw [Matrix.cramer_apply]
  apply size_det
  intro i k
  rw [Matrix.updateCol_apply]
  split
  · exact hb i
  · exact ha i k

def residual (A : Matrix (Fin r) (Fin r) ℤ[X]) (b u : Fin r → ℤ[X]) (z : ℤ[X]) :=
  u ⬝ᵥ A.cramer b - z * A.det

def rowHeight (r d H : ℕ) := (r+1)*((d+1)*H*detHeight r d H)

theorem size_residual (ha : ∀ i j, Size (A i j) d H) (hb : ∀ i, Size (b i) d H)
    (hu : ∀ i, Size (u i) d H) (hz : Size z d H) :
    Size (residual A b u z) (d+r*d) (rowHeight r d H) := by
  rw [rowHeight,Nat.succ_mul]
  exact (size_dot hu (size_cramer ha hb)).sub (hz.mul (size_det ha))

def rowBits (r d b : ℕ) := r+1 + (d+1+b + detBits r d b)

theorem row_bits {w : ℕ} (r d : ℕ) (hh : H ≤ 2^w) :
    rowHeight r d H ≤ 2^rowBits r d w := by
  unfold rowHeight rowBits
  rw [pow_add,pow_add _ (d+1+w),pow_add _ (d+1)]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le
    (Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le hh) (det_bits r d hh))

end
end SLC.Uniform
