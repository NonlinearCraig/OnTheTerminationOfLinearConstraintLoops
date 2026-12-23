import SLC.Paper.RegularSignsGrowth

/-!
# Summing polynomial witnesses and retaining exactly their support

A positive coefficient of any successful witness can be shifted to
index zero and rescaled. Thus a coordinate failing its test must vanish
in every witness. Summing all passing witnesses gives one trajectory
with the asserted support, and the growth obstruction controls all
omitted coordinates at once.
-/

namespace SLC.RegularSigns.Polynomial
open Finset

variable {D : ℕ} {I J X K : Type}
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup X] [Module K X]
  {U V : I → X →ₗ[K] K} {e : X →ₗ[K] K} {b : ℕ → X}

/-- The homogeneous part of the polynomial test. -/
def Admissible (U V : I → X →ₗ[K] K) (D : ℕ) (b : ℕ → X) : Prop :=
  b (D+1) = 0 ∧ ∀ i ≤ D, ∀ j, 0 ≤ U j (b i) + V j (b i) + V j (b (i+1))

omit [IsStrictOrderedRing K] in
theorem Admissible.nonnegative (h : Admissible U V D b)
    (row : ∃ j, U j = e ∧ V j = 0) (i : ℕ) (hi : i ≤ D) : 0 ≤ e (b i) := by
  obtain ⟨j,hu,hv⟩ := row
  simpa only [hu,hv,LinearMap.zero_apply,add_zero] using h.2 i hi j

/-- Normalize the suffix starting at a positive coefficient. -/
theorem Admissible.pass (h : Admissible U V D b)
    (i : ℕ) (hi : i ≤ D) (hp : 0 < e (b i)) : ∃ z, Test U V e D z := by
  let z (n : ℕ) := if n ≤ D then b n else 0
  have same (n : ℕ) (hn : n ≤ D+1) : z n = b n := by
    by_cases r : n ≤ D
    · exact if_pos r
    rw [show n = D+1 by omega]
    simp [z,h.1]
  have ok (n : ℕ) (j : I) : 0 ≤ U j (z n) + V j (z n) + V j (z (n+1)) := by
    by_cases r : n ≤ D
    · rw [same n (by omega),same (n+1) (by omega)]
      exact h.2 _ r _
    simp [z,r,show ¬n+1 ≤ D by omega]
  let c := (e (b i))⁻¹
  refine ⟨fun n => c • z (i+n),?_,?_,fun n _ j => ?_⟩
  · simp [z,show ¬i+(D+1) ≤ D by omega]
  · simp only [add_zero,same i (by omega),map_smul,smul_eq_mul,c,inv_mul_cancel₀ hp.ne',
      le_refl]
  simp only [map_smul,smul_eq_mul,← mul_add,← add_assoc]
  exact mul_nonneg (inv_pos.mpr hp).le (ok _ _)

theorem Admissible.silent (h : Admissible U V D b)
    (row : ∃ j, U j = e ∧ V j = 0) (no : ¬ ∃ z, Test U V e D z) (n : ℕ) :
    e (newton D b n) = 0 := by
  rw [newton_eval]
  refine sum_eq_zero fun i hi => ?_
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  have ub : e (b i) ≤ 0 := le_of_not_gt (fun p => no (h.pass i le p))
  rw [le_antisymm ub (h.nonnegative row i le),mul_zero]

theorem Admissible.valid (h : Admissible U V D b) (n : ℕ) (j : I) :
    0 ≤ U j (newton D b n) + V j (newton D b (n+1)) := by
  rw [newton_succ b h.1,map_add,newton_eval,newton_eval,newton_eval,← add_assoc,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_nonneg
  intro i hi
  rw [← mul_add,← mul_add]
  exact mul_nonneg (Nat.cast_nonneg _) (h.2 i (Nat.le_of_lt_succ (mem_range.mp hi)) j)

theorem Admissible.sum (s : Finset J) (w : J → ℕ → X) (h : ∀ j ∈ s, Admissible U V D (w j)) :
    Admissible U V D (fun i => ∑ j ∈ s, w j i) := by
  refine ⟨sum_eq_zero fun j hj => (h j hj).1,fun i hi k => ?_⟩
  simp only [map_sum,← sum_add_distrib]
  exact sum_nonneg fun j hj => (h j hj).2 i hi k

/-- Every selected coordinate is positive with a common unit margin or
identically zero. The dimension bound on the degree stays unchanged. -/
theorem common_witness [Fintype J] (U V : I → X →ₗ[K] K) (E : J → X →ₗ[K] K)
    (rows : ∀ j, ∃ i, U i = E j ∧ V i = 0) (D : ℕ) :
    ∃ x : ℕ → X, (∀ n i, 0 ≤ U i (x n) + V i (x (n+1))) ∧
      (∀ a : X →ₗ[K] K, Degree D (fun n => a (x n))) ∧
      ∀ j, ((∃ z, Test U V (E j) D z) → ∀ n, 1 ≤ E j (x n)) ∧
        ((¬ ∃ z, Test U V (E j) D z) → ∀ n, E j (x n) = 0) := by
  classical
  have pick (j : J) : ∃ b, Admissible U V D b ∧
      ((∃ z, Test U V (E j) D z) → 1 ≤ E j (b 0)) := by
    by_cases h : ∃ z, Test U V (E j) D z
    · obtain ⟨z,h⟩ := h
      exact ⟨z,⟨h.1,h.2.2⟩,fun _ => h.2.1⟩
    exact ⟨fun _ => 0,by simp [Admissible],fun t => (h t).elim⟩
  choose w hw hp using pick
  let z (i : ℕ) := ∑ j, w j i
  have hz : Admissible U V D z := Admissible.sum univ w fun j _ => hw j
  refine ⟨newton D z,hz.valid,fun a => degree_newton a z hz.1,fun j => ⟨fun p => ?_,
    hz.silent (rows j)⟩⟩
  have pass : Test U V (E j) D z := by
    refine ⟨hz.1,?_,hz.2⟩
    unfold z
    rw [map_sum]
    exact (hp j p).trans (single_le_sum (fun i _ => (hw i).nonnegative (rows j) 0
      (Nat.zero_le _)) (mem_univ j))
  exact pass.margin (rows j)

/-- Extract the support and get the partial sum bound simultaneously. -/
theorem support [Fintype I] [Fintype J] (U V : I → (Fin D → ℝ) →ₗ[ℝ] ℝ)
    (E : J → (Fin D → ℝ) →ₗ[ℝ] ℝ) (rows : ∀ j, ∃ i, U i = E j ∧ V i = 0)
    (y : ℕ → Fin D → ℝ) (edges : ∀ n i, 0 ≤ U i (y n) + V i (y (n+1)))
    (growth : Subexponential y) :
    ∃ x : ℕ → Fin D → ℝ, (∀ n i, 0 ≤ U i (x n) + V i (x (n+1))) ∧
      (∀ a : (Fin D → ℝ) →ₗ[ℝ] ℝ, Degree D (fun n => a (x n))) ∧
      ∀ j, (∀ n, 1 ≤ E j (x n)) ∨ ((∀ n, E j (x n) = 0) ∧
        BoundedSum (fun n => E j (y n))) := by
  obtain ⟨x,ok,deg,sel⟩ := common_witness U V E rows D
  refine ⟨x,ok,deg,fun j => ?_⟩
  by_cases h : ∃ b, Test U V (E j) D b
  · exact .inl ((sel j).1 h)
  obtain ⟨i,hu,hv⟩ := rows j
  have nn (n : ℕ) : 0 ≤ E j (y n) := by
    simpa only [hu,hv,LinearMap.zero_apply,add_zero] using edges n i
  exact .inr ⟨(sel j).2 h,failed_bound h y edges nn growth⟩

end SLC.RegularSigns.Polynomial
