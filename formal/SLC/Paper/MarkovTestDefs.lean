import SLC.Paper.Hull
import Mathlib.Data.Matrix.Basic

/-!
# Finite coordinate-pair tests for a matrix orbit, Theorem 51

The convex weights are taken in the scalar field. Stochasticity and pair
disjointness are promises on the input and unnecessary for the equivalence.
-/

namespace SLC.Markov
open Matrix Reachable Finset

variable {m n : ℕ} {K : Type} [Field K]
  (P : Matrix (Fin n) (Fin n) K) (p : Fin n → K) (a b : Fin m → Fin n)
  (N : ℕ) [LinearOrder K]

/-- Some distribution in the finite orbit hull equalizes all the pairs. -/
def Hit : Prop :=
  ∃ q, InHull (fun j : Fin (N+1) => (P ^ j.val) *ᵥ p) q ∧ ∀ i, q (a i) = q (b i)

/-- Projecting to the coordinate differences commutes with convex combinations. -/
theorem hit_iff : Hit P p a b N ↔
    InHull (fun j : Fin (N+1) => fun i => ((P ^ j.val) *ᵥ p) (a i) -
      ((P ^ j.val) *ᵥ p) (b i)) 0 := by
  constructor
  · rintro ⟨q, ⟨w, hw, sw, rfl⟩, h⟩
    refine ⟨w, hw, sw, ?_⟩
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib, Pi.zero_apply]
    exact sub_eq_zero.mpr (by simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h i)
  · rintro ⟨w, hw, sw, h⟩
    refine ⟨_, ⟨w, hw, sw, rfl⟩, fun i => ?_⟩
    have hi := congrFun h i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib, Pi.zero_apply] at hi ⊢
    exact sub_eq_zero.mp hi

end SLC.Markov
