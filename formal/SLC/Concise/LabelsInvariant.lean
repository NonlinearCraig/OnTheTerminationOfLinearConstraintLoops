import SLC.Concise.LabelsCore
import SLC.Paper.IntegerHullSupport

/-!
# Why only the first n iterates are needed

Instead of computing a characteristic polynomial, take a dependence
among d,Md,...,Mⁿd and shift it until its last nonzero coefficient is
at index n. This proves exactly the kernel invariance we use.
-/

namespace SLC.Labels
open Finset

variable {n r : ℕ} (P : Rows n r) (M : Vec n →+ Vec n)

theorem expansion (F : Vec n →+ ℤ) (x : Vec n) :
    F x = ∑ k, x k * F (Rows.unitVec k) := by
  have e : ∑ k, x k • Rows.unitVec k = x := by
    funext i
    simp [sum_apply,Rows.unitVec,mul_ite]
  have u := congrArg F e
  rw [map_sum] at u
  simp only [map_zsmul] at u
  simpa only [zsmul_eq_mul,Int.cast_id] using u.symm

private theorem linear_combination (F : Vec n →+ ℤ) {I : Type} [Fintype I]
    (x : I → Vec n) (w : I → ℚ) (h : ∀ j, ∑ i, w i * (x i j : ℚ) = 0) :
    ∑ i, w i * (F (x i) : ℚ) = 0 := by
  simp only [expansion F (x _),Int.cast_sum,Int.cast_mul,mul_sum,← mul_assoc]
  rw [sum_comm]
  exact sum_eq_zero fun j _ => by rw [← sum_mul,h j,zero_mul]

/-- A scalar output vanishing through n−1 also vanishes at step n. -/
theorem next_zero (F : Vec n →+ ℤ) (d : Vec n)
    (init : ∀ j < n, F (power M j d) = 0) : F (power M n d) = 0 := by
  classical
  let x (i : Fin (n+1)) := power M i.val d
  obtain ⟨w,_,⟨a,ha⟩,eq⟩ := IntegerHull.null_vector univ univ
    (fun (j : Fin n) (i : Fin (n+1)) => (x i j : ℚ)) (by simp)
  let S := univ.filter (fun i => w i ≠ 0)
  obtain ⟨b,hb,maxb⟩ := exists_max_image S Fin.val ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have nz : w b ≠ 0 := (mem_filter.mp hb).2
  have rel := linear_combination (F.comp (power M (n-b.val))) x w (fun j => eq j (mem_univ j))
  have shift (j) : (F.comp (power M (n-b.val))) (x j) = F (power M (n-b.val+j.val) d) :=
    congrArg F (power_add M _ _ d).symm
  rw [sum_eq_single b] at rel
  · rw [shift,Nat.sub_add_cancel (by omega : b.val ≤ n)] at rel
    exact_mod_cast (mul_eq_zero.mp rel).resolve_left nz
  · intro j _ ne
    by_cases zero : w j = 0
    · rw [zero,zero_mul]
    have le := maxb j (mem_filter.mpr ⟨mem_univ _,zero⟩)
    have lt : j.val < b.val := lt_of_le_of_ne le (fun h => ne (Fin.ext h))
    rw [shift,init _ (by omega),Int.cast_zero,mul_zero]
  · simp

theorem invariant (d : Vec n) (h : label P M d = 0) : label P M (M d) = 0 := by
  funext j i
  have base (t : ℕ) (ht : t < n) : observe P M i (power M t d) = 0 :=
    congrFun (congrFun h ⟨t,ht⟩) i
  change observe P M i (power M (j.val+1) d) = 0
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt j.isLt) with lt | e
  · exact base _ lt
  · rw [show j.val+1 = n from e]
    exact next_zero M _ d base

/-- Both the offset and the next label are uniquely determined. -/
theorem determine (funct : Functional P) {x y a b : Vec n}
    (e : P.Step x y) (f : P.Step a b) (eq : label P M x = label P M a) :
    y - M x = b - M a ∧ label P M y = label P M b := by
  have off := common_source P M funct e f eq
  have same : label P M (M x) = label P M (M a) := by
    have h := invariant P M (x-a) (by rw [map_sub,eq,sub_self])
    rwa [map_sub,map_sub,sub_eq_zero] at h
  have result := congrArg (label P M) off
  rw [map_sub,map_sub,same,sub_left_inj] at result
  exact ⟨off,result⟩

end SLC.Labels
