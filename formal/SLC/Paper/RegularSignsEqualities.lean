import SLC.Paper.RegularSigns65

/-!
# Real regularization for homogeneous linear equalities

The equations are converted to a first-degree polynomial matrix. Remove
all eventually zero coordinates on one common tail. Then restore them
as exact zeros in the output and shift past the common positivity cutoff.
-/

open Polynomial

namespace SLC.RegularSigns
open Finset
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

private theorem positive_system (A B : I → (J → ℝ) →ₗ[ℝ] ℝ)
    (x : ℕ → J → ℝ) (eq : ∀ n i, A i (x n) + B i (x (n+1)) = 0)
    (nn : ∀ n j, 0 ≤ x n j) (often : ∀ j N, ∃ n ≥ N, 0 < x n j) :
    ∃ y : ℕ → J → ℝ, (∀ n i, A i (y n) + B i (y (n+1)) = 0) ∧
      (∀ n j, 0 < y n j) ∧ ∀ j, Split (fun n => y n j) := by
  classical
  let e (i j : J) : ℝ := if i = j then 1 else 0
  have expand (f : (J → ℝ) →ₗ[ℝ] ℝ) (v : J → ℝ) :
      ∑ j, f (e j) * v j = f v := by
    have basis : v = ∑ i, v i • e i := by funext j; simp [Finset.sum_apply,e,mul_ite]
    conv => rhs; rw [basis,map_sum]
    exact sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul,mul_comm]
  let T (i : I) (j : J) := C (A i (e j)) + C (B i (e j)) * X
  have eval (u : J → Shift.Seq) (i : I) (n : ℕ) : Shift.rows T u i n =
      A i (fun j => u j n) + B i (fun j => u j (n+1)) := by
    have shift (y : Shift.Seq) : Shift.act X y n = y (n+1) := by
      simpa only [pow_one] using Shift.act_shift y 1 n
    simp only [Shift.rows,T,Shift.act_add,Shift.act_mul,Shift.act_const,Finset.sum_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,shift,sum_add_distrib]
    rw [← expand (A i) (fun j => u j n),← expand (B i) (fun j => u j (n+1))]
  let v (j : J) (n : ℕ) := x n j
  have input : Shift.Input T v := ⟨fun i => funext fun n => (eval v i n).trans (eq n i),
    fun j n => nn n j,often⟩
  obtain ⟨t,_,pos,y,⟨z,blocks,decomp⟩,good,large⟩ := Shift.ordinary I J T v input
  have split (j : J) : Split (y j) := by
    rw [decomp]
    have f := Split.sum t (fun a => z a j)
      (fun a ha => (blocks a ha j).split (pos a ha))
    rw [show (∑ a ∈ t, z a) j = fun n => ∑ a ∈ t, z a j n by funext n; simp only [Finset.sum_apply]]
    exact f
  have positive (j : J) : ∃ N, ∀ n ≥ N, 0 < y j n := by
    obtain ⟨a,ha,h,_⟩ := large j
    exact h.positive (pos _ ha)
  choose cut ok using positive
  let N := ∑ j, cut j
  refine ⟨fun n j => y j (n+N),fun n i => ?_,fun n j => ?_,fun j => (split j).shift N⟩
  · simp only [show n+1+N=n+N+1 by omega]
    exact (eval y i (n+N)).symm.trans (congrFun (good i) (n+N))
  have le : cut j ≤ N := single_le_sum (fun j _ => Nat.zero_le (cut j)) (mem_univ j)
  exact ok _ _ (le.trans (Nat.le_add_left _ _))

/-- Exact restoration of deleted zero coordinates, with strict positivity
of every coordinate that was positive infinitely often. -/
theorem regularize_equalities (A B : I → (J → ℝ) →ₗ[ℝ] ℝ)
    (x : ℕ → J → ℝ) (eq : ∀ n i, A i (x n) + B i (x (n+1)) = 0)
    (nn : ∀ n j, 0 ≤ x n j) :
    ∃ y : ℕ → J → ℝ, (∀ n i, A i (y n) + B i (y (n+1)) = 0) ∧
      (∀ n j, 0 ≤ y n j) ∧ (∀ j, Split (fun n => y n j)) ∧
      ∀ j, ((∀ N, ∃ n ≥ N, 0 < x n j) → ∀ n, 0 < y n j) ∧
        ((¬ ∀ N, ∃ n ≥ N, 0 < x n j) → ∀ n, y n j = 0) := by
  classical
  let P (j : J) := ∀ N, ∃ n ≥ N, 0 < x n j
  have time (j : J) : ∃ N, ¬ P j → ∀ n ≥ N, x n j = 0 := by
    by_cases h : P j
    · exact ⟨0,fun no => (no h).elim⟩
    unfold P at h
    push Not at h
    obtain ⟨N,hN⟩ := h
    exact ⟨N,fun _ n hn => le_antisymm (hN n hn) (nn _ _)⟩
  choose cut silent using time
  let N := ∑ j, cut j
  let restore : ({j // P j} → ℝ) →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun u j => if h : P j then u ⟨j,h⟩ else 0
      map_add' := by
        intro u v; funext j; by_cases h : P j <;> simp [h]
      map_smul' := by
        intro a u; funext j; by_cases h : P j <;> simp [h] }
  let u (n : ℕ) (j : {j // P j}) := x (n+N) j.val
  have back (n : ℕ) : restore (u n) = x (n+N) := by
    funext j
    by_cases h : P j
    · simp [restore,u,h]
    have le : cut j ≤ N := single_le_sum (fun j _ => Nat.zero_le (cut j)) (mem_univ j)
    simp only [restore,LinearMap.coe_mk,AddHom.coe_mk,dif_neg h]
    exact (silent j h _ (le.trans (Nat.le_add_left _ _))).symm
  have often (j : {j // P j}) (M : ℕ) : ∃ n ≥ M, 0 < u n j := by
    obtain ⟨n,hn,p⟩ := j.property (M+N)
    exact ⟨n-N,by omega,by simpa only [u,show n-N+N=n by omega] using p⟩
  have input (n : ℕ) (i : I) : A i (restore (u n)) + B i (restore (u (n+1))) = 0 := by
    rw [back,back,show n+1+N=n+N+1 by omega]
    exact eq _ _
  obtain ⟨v,valid,pos,split⟩ := positive_system (fun i => (A i).comp restore)
    (fun i => (B i).comp restore) u input (fun _ _ => nn _ _) often
  have active (j : J) (h : P j) (n : ℕ) : restore (v n) j = v n ⟨j,h⟩ := by simp [restore,h]
  have off (j : J) (h : ¬ P j) (n : ℕ) : restore (v n) j = 0 := by simp [restore,h]
  refine ⟨fun n => restore (v n),valid,fun n j => ?_,fun j => ?_,fun j => ⟨fun h n => ?_,off j⟩⟩
  · by_cases h : P j
    · exact (pos n ⟨j,h⟩).le.trans_eq (active j h n).symm
    exact (off j h n).ge
  · by_cases h : P j
    · simpa only [active j h] using split ⟨j,h⟩
    simpa only [off j h] using (Split.zero (K := ℝ))
  exact (pos n ⟨j,h⟩).trans_eq (active j h n).symm

end
end SLC.RegularSigns
