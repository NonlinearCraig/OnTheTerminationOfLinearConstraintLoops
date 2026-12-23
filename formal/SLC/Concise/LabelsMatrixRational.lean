import SLC.Concise.LabelsMatrix

/-!
# A finite test implies a uniform bound on all rational deviations

Decompose the input edge into short integral homogeneous summands.
At scale zero the candidate matrix was checked explicitly. At positive
scale the absolute error is at most the scale times a common bound.
-/

namespace SLC.Labels
open Finset IntegerHull IntegerHull.Box Separations

variable {n r b m : ℕ} (P : Rows n r) (M : Vec n →+ Vec n)

def residual (i : Fin n) : QEdge n →ₗ[ℚ] ℚ where
  toFun z := z.2 i - ∑ j, (M (Rows.unitVec j) i : ℚ) * z.1 j
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,sum_add_distrib]
    ring
  map_smul' t x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    rw [mul_sub,mul_sum]
    exact congrArg (_ - ·) (sum_congr rfl fun j _ => mul_left_comm _ _ _)

theorem residual_lift (i : Fin n) (z : ZEdge n) :
    residual M i (liftPair z) = ((z.2 i - M z.1 i : ℤ) : ℚ) := by
  rw [entry]
  rcases z with ⟨x,y⟩
  simp [residual,liftPair_apply,castVec,mul_comm]

def errorBits (n b m : ℕ) := rayExponent n b + m+n+1

theorem rational_bound (hp : Height P (2^b)) (hm : MatrixSize M m) (h : Tested P M b)
    {z : QEdge n} (e : Over ℚ P z.1 z.2) (i : Fin n) :
    |residual M i z| ≤ (2 : ℚ)^errorBits n b m := by
  obtain ⟨J,inst,v,s,w,_,ok,nn,mass,total⟩ := decompose P (Nat.pow_pos (by decide)) hp e
  let D := (2 : ℚ)^errorBits n b m
  have le (j : J) : |residual M i (liftPair (v j))| ≤ s j * D := by
    have size : Bounded (2^rayExponent n b) (v j) :=
      ⟨fun k => ((ok j).2.1.1 k).trans (bound_pow n b),
       fun k => ((ok j).2.1.2 k).trans (bound_pow n b)⟩
    rw [residual_lift]
    by_cases hzero : s j = 0
    · have mem : v j ∈ rays P b := by
        refine (rays_iff P _).mpr ⟨size,fun k => ?_⟩
        have dir := (ok j).2.2 k
        rw [hzero,Nat.cast_zero,zero_mul,form_lift] at dir
        exact_mod_cast dir
      rw [h _ mem]
      simp [hzero]
    · have up : |(((v j).2 i - M (v j).1 i : ℤ) : ℚ)| ≤ D := by
        have norm := offset_size M hm (x := (v j).1) (y := (v j).2)
          (w := rayExponent n b) (fun k => small_iff.mpr (size.1 k))
          (fun k => small_iff.mpr (size.2 k)) i
        unfold D errorBits
        exact_mod_cast (show |(v j).2 i - M (v j).1 i| ≤ (2:ℤ)^(rayExponent n b + m+n+1)
          from norm)
      exact up.trans (le_mul_of_one_le_left (by unfold D; positivity)
        (by exact_mod_cast (show 1 ≤ s j by omega)))
  rw [← total,map_sum]
  calc
    _ ≤ ∑ j, |residual M i (w j • liftPair (v j))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, w j * s j * D := by
      refine sum_le_sum fun j _ => ?_
      rw [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (nn j),mul_assoc]
      exact mul_le_mul_of_nonneg_left (le j) (nn j)
    _ = _ := by rw [← sum_mul,mass,one_mul]

end SLC.Labels
