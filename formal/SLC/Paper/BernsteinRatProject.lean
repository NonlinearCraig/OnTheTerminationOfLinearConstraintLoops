import SLC.Paper.Farkas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Algebra.Rat

/-!
# Finite strict positivity under rational specialization

For any finite set of positive real numbers a single rational linear
functional takes positive values on the whole set. This preserves all
rational linear relations including those involving the objective.
-/

namespace SLC.Saturated
open Finset

theorem positive_projection {I : Type} [Fintype I] (r : I → ℝ) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ i, 0 < r i → 0 < f (r i) := by
  classical
  let T := {i : I // 0 < r i}
  let L (i : T) : (ℝ →ₗ[ℚ] ℚ) →ₗ[ℚ] ℚ := LinearMap.applyₗ (r i.val)
  suffices h : ∃ f, ∀ i : T, 1 ≤ L i f by
    obtain ⟨f,hf⟩ := h
    exact ⟨f,fun i hi => zero_lt_one.trans_le (hf ⟨i,hi⟩)⟩
  by_contra h
  obtain ⟨w,hw,cancel,pos⟩ := (SLC.Paper.farkas L (fun _ => 1)).mp h
  have van : ∑ i, w i • r i.val = (0:ℝ) := by
    apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
    intro f
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    exact cancel f
  have nil (i : T) : w i = 0 := by
    have le := (single_le_sum (f := fun j : T => w j • r j.val)
      (fun j _ => by
        change 0 ≤ w j • r j.val
        rw [Rat.smul_def]
        exact mul_nonneg (Rat.cast_nonneg.mpr (hw j)) j.property.le) (mem_univ i)).trans_eq van
    refine le_antisymm (le_of_not_gt fun h => le.not_gt ?_) (hw i)
    change 0 < w i • r i.val
    rw [Rat.smul_def]
    exact mul_pos (Rat.cast_pos.mpr h) i.property
  simp [nil] at pos

theorem projection_mul (f : ℝ →ₗ[ℚ] ℚ) (u : ℝ) (q : ℚ) :
    f (u * q) = f u * q := by
  rw [mul_comm,mul_comm (f u)]
  simpa only [Rat.smul_def,Rat.cast_id] using f.map_smul q u

end SLC.Saturated
