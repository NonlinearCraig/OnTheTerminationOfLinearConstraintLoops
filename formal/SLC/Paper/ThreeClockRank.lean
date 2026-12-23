import SLC.Paper.SmallRowsMatrix
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases

/-!
# The common linear part in Appendix B

Identify the image of the nilpotent part with the free integer module
of rank three by a linear equivalence, and give an actual three-element
basis. Its generators have 2 in one position row and zero elsewhere.
-/

namespace RC3.SmallRows

open Axis

def N : (Axis → ℤ) →ₗ[ℤ] (Axis → ℤ) where
  toFun := shear
  map_add' x y := by funext i; cases i <;> simp [shear,mul_add]
  map_smul' a x := by funext i; cases i <;> simp [shear,mul_left_comm]

theorem N_square : N.comp N = 0 := by
  apply LinearMap.ext
  exact square_zero

def generators (u : Fin 3 → ℤ) : LinearMap.range N :=
  ⟨imageAt (u 0) (u 1) (u 2),(three_generators _).mpr ⟨_,_,_,rfl⟩⟩

def imageEquiv : (Fin 3 → ℤ) ≃ₗ[ℤ] LinearMap.range N where
  toFun := generators
  invFun x := fun i => if i = 0 then x.val x0 / 2 else if i = 1 then x.val x1 / 2 else x.val x2 / 2
  left_inv u := by
    funext i
    fin_cases i <;> simp [generators,imageAt]
  right_inv x := by
    apply Subtype.ext
    obtain ⟨a,b,c,h⟩ := (three_generators x.val).mp x.property
    simp only [generators,← h]
    funext i
    cases i <;> simp [imageAt]
  map_add' u v := by
    apply Subtype.ext
    funext i
    cases i <;> simp [generators,imageAt,mul_add]
  map_smul' a u := by
    apply Subtype.ext
    funext i
    cases i <;> simp [generators,imageAt,mul_left_comm]

noncomputable def rangeBasis : Module.Basis (Fin 3) ℤ (LinearMap.range N) :=
  (Pi.basisFun ℤ (Fin 3)).map imageEquiv

theorem rank_three : Nonempty (Module.Basis (Fin 3) ℤ (LinearMap.range N)) := ⟨rangeBasis⟩

theorem dimension : Fintype.card Axis = 13 := by decide

theorem ten_guards : Fintype.card {i : Axis // guarded i} = 10 := by decide

theorem fixed_update (x : X) (d : D) :
    coord (adv x d) = coord x + N (coord x) + offset d := funext (numerical x d)

end RC3.SmallRows
