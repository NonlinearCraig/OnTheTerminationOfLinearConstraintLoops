import SLC.Paper.Farkas
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.BigOperators

/-!
# Rational approximation inside a polyhedron

For each real point, constrain the coordinates to arbitrarily small closed
rational intervals containing that point. Infeasibility over ℚ would give
rational multipliers. Their cancellation extends to ℝ by evaluating on
each coordinate vector, contradicting the chosen real point. All active
equalities are preserved without requiring any ambient interior.
-/

namespace SLC.Paper
open Finset

variable {J I : Type} [Fintype J] [Fintype I]

/-- A rational system feasible over an ordered field is feasible over ℚ. -/
theorem rational_feasible {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : I → J → ℚ) (c : I → ℚ) (x : J → K)
    (hx : ∀ i, (c i : K) ≤ ∑ j, (A i j : K) * x j) :
    ∃ y : J → ℚ, ∀ i, c i ≤ ∑ j, A i j * y j := by
  classical
  let row (i : I) : (J → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun y => ∑ j, A i j * y j
      map_add' := by
        intro u v
        simp only [Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := by
        intro t u
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  change ∃ y, ∀ i, c i ≤ row i y
  by_contra h
  obtain ⟨w,hn,hz,hp⟩ := (farkas row c).mp h
  have cancel (j : J) : ∑ i, (w i : K) * (A i j : K) = 0 := by
    have eq : ∑ i, w i * A i j = 0 := by
      let e (k : J) : ℚ := if j = k then 1 else 0
      have eval (i : I) : row i e = A i j := by
        change ∑ k, A i k * e k = A i j
        simp only [e,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq]
      simpa only [eval] using hz e
    simpa only [Rat.cast_sum,Rat.cast_mul,Rat.cast_zero] using
      congrArg (fun q : ℚ => (q : K)) eq
  have pos : 0 < ∑ i, (w i : K) * (c i : K) := by
    simpa only [Rat.cast_sum, Rat.cast_mul] using (Rat.cast_pos (K := K)).mpr hp
  apply pos.not_ge
  calc
    ∑ i, (w i : K) * (c i : K) ≤ ∑ i, (w i : K) * (∑ j, (A i j : K) * x j) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (Rat.cast_nonneg.mpr (hn i))
    _ = 0 := by
      simp only [mul_sum, ← mul_assoc]
      rw [sum_comm]
      apply sum_eq_zero
      intro j _
      rw [← sum_mul, cancel, zero_mul]

/-- Rational points satisfying all the original weak constraints are dense
in the real solution set, in coordinatewise distance. -/
theorem dense_rows (A : I → J → ℚ) (c : I → ℚ) (x : J → ℝ)
    (hx : ∀ i, (c i : ℝ) ≤ ∑ j, (A i j : ℝ) * x j) (ε : ℝ) (he : 0 < ε) :
    ∃ y : J → ℚ, (∀ i, c i ≤ ∑ j, A i j * y j) ∧
      ∀ j, |(y j : ℝ) - x j| < ε := by
  classical
  choose l l₁ l₂ using fun j => exists_rat_btwn (sub_lt_self (x j) he)
  choose u u₁ u₂ using fun j => exists_rat_btwn (lt_add_of_pos_right (x j) he)
  let M : I ⊕ J ⊕ J → J → ℚ :=
    Sum.elim A (Sum.elim (fun j k => if j = k then 1 else 0)
      (fun j k => if j = k then -1 else 0))
  let b : I ⊕ J ⊕ J → ℚ := Sum.elim c (Sum.elim l fun j => -u j)
  have realBox : ∀ i, (b i : ℝ) ≤ ∑ j, (M i j : ℝ) * x j := by
    rintro (i | j | j)
    · exact hx i
    · simpa [M, b, apply_ite (fun q : ℚ => (q : ℝ)), ite_mul] using (l₂ j).le
    · simpa [M, b, apply_ite (fun q : ℚ => (q : ℝ)), ite_mul] using (u₁ j).le
  obtain ⟨y, hy⟩ := rational_feasible M b x realBox
  refine ⟨y,fun i => hy (.inl i),fun j => ?_⟩
  have yl : l j ≤ y j := by simpa [M,b,ite_mul] using hy (.inr (.inl j))
  have yu : y j ≤ u j := by simpa [M,b,ite_mul] using hy (.inr (.inr j))
  have low := lt_of_lt_of_le (l₁ j) ((Rat.cast_le (K := ℝ)).mpr yl)
  have high := lt_of_le_of_lt ((Rat.cast_le (K := ℝ)).mpr yu) (u₂ j)
  exact abs_sub_lt_iff.mpr ⟨sub_lt_iff_lt_add'.mpr high, sub_lt_comm.mp low⟩

end SLC.Paper
