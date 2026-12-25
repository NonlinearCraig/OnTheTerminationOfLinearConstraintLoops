import SLC.FlowRows
import SLC.BellmanCast
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Pi

/-! # Lifting the finite system of flow equations to the reals -/
namespace SLC.FlowRows
open Bellman Finset

variable {r : ℕ} (A : Model ℚ r)

def up (w : Weights A) : Weights (liftModel ℝ A) := fun i a => w i a

theorem lhs_cast (w : Weights A) (j : Row A) :
    lhs (liftModel ℝ A) j (up A w) = (lhs A j w : ℝ) := by
  rcases j with ⟨i,a⟩|⟨i,b⟩|⟨i,b⟩
  · rfl
  · cases b <;> simp [lhs,out,up,liftModel,Rat.cast_sum]
  · cases b <;> simp [lhs,into,up,liftModel,liftVec,Rat.cast_sum]

private theorem span (L : Weights (liftModel ℝ A) →ₗ[ℝ] ℝ)
    (vanish : ∀ w, L (up A w) = 0) (y : Weights (liftModel ℝ A)) : L y = 0 := by
  let e (i : Fin r) (a : Fin (A.count i+1)) : Weights A :=
    fun j b => if i = j ∧ a.val = b.val then 1 else 0
  have eq : y = ∑ i, ∑ a : Fin (A.count i+1), y i a • up A (e i a) := by
    funext j b
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · change Fin (A.count j+1) at b
      simp [up,e,Fin.val_inj,apply_ite Rat.cast,mul_ite]
    · intro i _ ne
      simp [up,e,ne]
    · simp
  rw [eq,map_sum]
  exact sum_eq_zero fun i _ => by
    rw [map_sum]
    exact sum_eq_zero fun a _ => by rw [map_smul,vanish,smul_zero]

theorem cancel_cast (w : Row A → ℚ) (h : ∀ x, (∑ i, w i * lhs A i x) = 0)
    (y : Weights (liftModel ℝ A)) :
    (∑ i : Row A, (w i : ℝ) * lhs (liftModel ℝ A) i y) = 0 := by
  let L : Weights (liftModel ℝ A) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i : Row A, (w i : ℝ) * lhs (liftModel ℝ A) i x
      map_add' := by intros; simp only [map_add,mul_add,sum_add_distrib]
      map_smul' := by
        intro a x
        simp only [map_smul,smul_eq_mul,RingHom.id_apply,mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  apply span A L _ y
  intro x
  change (∑ i : Row A, (w i : ℝ) * lhs (liftModel ℝ A) i (up A x)) = 0
  simp_rw [lhs_cast A]
  exact_mod_cast h x

end SLC.FlowRows
