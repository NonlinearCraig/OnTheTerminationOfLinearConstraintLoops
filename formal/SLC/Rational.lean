import SLC.Compactness
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-!
# The statement with rational data

Clear the denominators of the entire augmented matrix, including the
right-hand side. No assumption about integrality of the coefficients is
needed in the final path statements.
-/

namespace SLC

variable {d r : ℕ} (A B : Matrix (Fin r) (Fin d) ℚ) (h : Fin r → ℚ)

def rationalStep (x y : Vec d) : Prop :=
  ∀ i, h i ≤ (∑ j, A i j * (x j : ℚ)) + ∑ j, B i j * (y j : ℚ)

private def aug : Matrix (Fin r) (Option (Fin d ⊕ Fin d)) ℚ :=
  Matrix.of fun i k => match k with
    | none => h i
    | some (.inl j) => A i j
    | some (.inr j) => B i j

def clearRows : Rows d r :=
  let M := (aug A B h).num
  { rhs := fun i => M i none
    lhs := fun i =>
      { toFun := fun p => (∑ j, M i (some (.inl j)) * p.1 j) +
                            ∑ j, M i (some (.inr j)) * p.2 j
        map_zero' := by simp
        map_add' := by
          intro p q
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          omega } }

theorem clearRows_correct : (clearRows A B h).Step = rationalStep A B h := by
  let M := aug A B h
  have pos : (0 : ℚ) < M.den := Nat.cast_pos.mpr (Nat.pos_of_ne_zero M.den_ne_zero)
  have coeff (i j) : (M.num i j : ℚ) = M i j * M.den :=
    (div_eq_iff pos.ne').mp (M.num_div_den i j)
  funext x y
  apply propext
  unfold Rows.Step rationalStep
  apply forall_congr'
  intro i
  change M.num i none ≤ (∑ j, M.num i (some (.inl j)) * x j) +
    ∑ j, M.num i (some (.inr j)) * y j ↔ _
  rw [← Int.cast_le (R := ℚ), ← mul_le_mul_iff_left₀ pos (b := h i)]
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, coeff]
  simp only [M, aug, Matrix.of_apply, add_mul, Finset.sum_mul, mul_right_comm]

/-- Lemma 7, with both directions stated at a prescribed integer start. -/
theorem fixed_start (z : Vec d) :
    RunFrom (rationalStep A B h) z ↔ ∀ n, PathFrom (rationalStep A B h) z n := by
  rw [← clearRows_correct]
  exact (clearRows A B h).fixed_start z

/-- The quantifier equivalence in Proposition 8. -/
theorem nontermination_iff :
    Nontermination (rationalStep A B h) ↔
      ∃ z : Vec d, ∀ n, PathFrom (rationalStep A B h) z n :=
  exists_congr (fixed_start A B h)

theorem termination_iff :
    ¬ Nontermination (rationalStep A B h) ↔
      ∀ z : Vec d, ∃ n, ¬ PathFrom (rationalStep A B h) z n := by
  rw [nontermination_iff]
  simp only [not_exists, not_forall]

end SLC
