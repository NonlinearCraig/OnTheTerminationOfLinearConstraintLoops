import SLC.SpectrumHullCore
import SLC.RowMatrices
import Mathlib.Tactic.Ring

/-!
# Convex combinations respect the extracted matrices

Both the integer and field interpretations use the same two coefficient
matrices and the same right-hand side. This direction of the inclusion is
independent of the dimension and the structure of the constraints.
-/

namespace SLC.Spectrum

variable {d r : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def MatrixStep (P : Rows d r) (x y : Fin d → F) : Prop :=
  ∀ i, (P.rhs i : F) ≤ (∑ j, (P.A i j : F) * x j) + ∑ j, (P.B i j : F) * y j

theorem matrixStep_embed (P : Rows d r) (x y : Vec d) :
    MatrixStep P (embed F x) (embed F y) ↔ P.Step x y := by
  simp only [MatrixStep,embed,Rows.Step,Rows.lhs_eq]
  norm_cast

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem linear_mix (c : Fin d → ℤ) (x z : Fin d → F) (a b : F) :
    (∑ j, (c j : F) * (a • x + b • z) j) =
      a * (∑ j, (c j : F) * x j) + b * ∑ j, (c j : F) * z j := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem Hull.matrixStep {P : Rows d r} {x y : Fin d → F} (h : Hull P.Step x y) :
    MatrixStep P x y := by
  induction h with
  | basic he => exact (matrixStep_embed _ _ _).mpr he
  | @mix x y z w _ _ a b ha hb hab hx hz =>
    intro i
    rw [linear_mix,linear_mix]
    calc
      (P.rhs i : F) = a * (P.rhs i : F) + b * (P.rhs i : F) := by
        rw [← add_mul,hab,one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
        (mul_le_mul_of_nonneg_left (hz i) hb)
      _ = _ := by ring

end SLC.Spectrum
