import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

/-! The field inequalities, displacement chain (13) and multiphase ranking
used in Proposition 18. Indexing by natural numbers keeps depth zero
available for induction. Entries beyond the stated bounds are ignored. -/

namespace SLC.Chain

variable {K X I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module K X]

def Edge (A B : I → X →ₗ[K] K) (c : I → K) (x z : X) : Prop :=
  ∀ i, c i ≤ A i x + B i z

def Displacements (A B : I → X →ₗ[K] K) (c : I → K) (d : ℕ) : Prop :=
  ∃ (x : X) (y : ℕ → X), (∀ i, c i ≤ A i x + B i x + B i (y 0)) ∧
    ∀ j < d, ∀ i, 0 ≤ A i (y j) + B i (y j) + B i (y (j+1))

def Rank (R : X → X → Prop) (d : ℕ) (a : ℕ → X →ₗ[K] K) (b : ℕ → K) : Prop :=
  ∀ x z, R x z → ∃ i < d, 0 ≤ a i x + b i ∧
    (∀ j < i, a j x + b j ≤ 0) ∧ ∀ j ≤ i, 1 ≤ a j x - a j z

/-- Regard each row of a matrix as a linear functional. -/
def row {n : ℕ} (u : Fin n → K) : (Fin n → K) →ₗ[K] K where
  toFun x := ∑ i, u i * x i
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem row_apply {n : ℕ} (u x : Fin n → K) : row u x = ∑ i, u i * x i := rfl

end SLC.Chain
