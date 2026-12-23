import SLC.Concise.HeightGap
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Removing a characteristic root in the original coordinates

If x follows the affine recurrence then (D - z I) x follows the same
linear part with input (D - z I) e. A linear annihilating factor can
therefore be removed before applying the scalar estimate. This avoids
any condition-number loss from changing coordinates.
-/

namespace SLC.PeriodHeight

open Matrix Polynomial Finset

variable {s n : ℕ} {D : Matrix (Fin n) (Fin n) ℂ} {A E K : ℝ} {z : ℂ}
    {x e : ℕ → Fin n → ℂ}

theorem action (hA : 0 ≤ A) (hd : ∀ i j, ‖D i j‖ ≤ A)
    {v : Fin n → ℂ} (hv : ∀ j, ‖v j‖ ≤ E) (i : Fin n) :
    ‖(D *ᵥ v) i‖ ≤ n * A * E := by
  change ‖∑ j, D i j * v j‖ ≤ _
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j : Fin n, A * E := by
      refine sum_le_sum fun j _ => ?_
      rw [norm_mul]
      exact mul_le_mul (hd _ _) (hv _) (norm_nonneg _) hA
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem eigen_bound (hA : 0 ≤ A) (hd : ∀ i j, ‖D i j‖ ≤ A)
    (hz : z ∈ D.charpoly.roots) : ‖z‖ ≤ n * A := by
  have he := (mem_roots (D.charpoly_monic.ne_zero)).mp hz
  rw [IsRoot.def, eval_charpoly] at he
  obtain ⟨v,hv,eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  rw [sub_mulVec, sub_eq_zero] at eq
  have eq' : z • v = D *ᵥ v := by
    have hm : Matrix.scalar (Fin n) z = z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      by_cases ij : i = j <;> simp [ij]
    rw [hm, smul_mulVec, one_mulVec] at eq
    exact eq
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  change v j ≠ 0 at hj
  obtain ⟨i, _, hi⟩ := exists_max_image (univ : Finset (Fin n)) (fun i => ‖v i‖)
    ⟨j, mem_univ _⟩
  have hp := (norm_pos_iff.mpr hj).trans_le (hi j (mem_univ j))
  have hm := action hA hd (v := v) (fun l => hi l (mem_univ _)) i
  rw [← eq', Pi.smul_apply, smul_eq_mul, norm_mul] at hm
  exact le_of_mul_le_mul_right hm hp

noncomputable def remove (D : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (v : Fin n → ℂ) :=
  D *ᵥ v - z • v

theorem transformed (rec : ∀ t, x (t+1) = D *ᵥ x t + e t) (z : ℂ) (t : ℕ) :
    remove D z (x (t+1)) = D *ᵥ (remove D z (x t)) + remove D z (e t) := by
  rw [rec,remove,remove,remove,mulVec_add,smul_add,mulVec_sub,mulVec_smul]
  abel

theorem input (hA : 0 ≤ A) (hd : ∀ i j, ‖D i j‖ ≤ A)
    (he : ∀ t i, ‖e t i‖ ≤ E) (hz : ‖z‖ ≤ n * A) (t : ℕ) (i : Fin n) :
    ‖remove D z (e t) i‖ ≤ (n * A + n * A) * E := by
  rw [remove, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact add_le_add (action hA hd (he t) i) (mul_le_mul hz (he t i) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) hA))

noncomputable def factors (r : Multiset ℂ) : ℂ[X] := (r.map (X - C ·)).prod

theorem drop (r : Multiset ℂ) (z : ℂ) (v : Fin n → ℂ) :
    (aeval D (factors (z ::ₘ r))) *ᵥ v = (aeval D (factors r)) *ᵥ remove D z v := by
  rw [factors, Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul,
      ← mulVec_mulVec, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      sub_mulVec, smul_mulVec, one_mulVec]
  rfl

end SLC.PeriodHeight
