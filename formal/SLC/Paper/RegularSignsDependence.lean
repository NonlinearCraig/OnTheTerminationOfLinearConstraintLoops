import SLC.Paper.RegularSignsPolynomial
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# A finite dependence for the difference chain

Pivot the first nonzero row, omitting one column at each step. This
produces a relation for a row in terms of earlier rows and works even
when the very first functional is zero.
-/

namespace SLC.RegularSigns.Polynomial
open Finset

variable {K X J : Type} [Field K] {D : ℕ}

theorem dependent (s : Finset J) (h : s.card ≤ D) (f : ℕ → J → K) :
    ∃ a ≤ D, ∃ c : ℕ → K, ∀ j ∈ s, f a j = ∑ i ∈ range a, c i * f i j := by
  classical
  induction D generalizing s f with
  | zero =>
    have empty : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    exact ⟨0,le_rfl,fun _ => 0,fun j hj => by simp [empty] at hj⟩
  | succ D ih =>
    by_cases nz : ∃ j ∈ s, f 0 j ≠ 0
    · obtain ⟨p,hp,ne⟩ := nz
      let q (i : ℕ) := f (i+1) p / f 0 p
      let g (i : ℕ) (j : J) := f (i+1) j - q i * f 0 j
      have zero (i : ℕ) : g i p = 0 := by simp only [g,q,div_mul_cancel₀ _ ne,sub_self]
      have small : (s.erase p).card ≤ D := by rw [card_erase_of_mem hp]; omega
      obtain ⟨a,ha,c,hc⟩ := ih _ small g
      let v := q a - ∑ i ∈ range a, c i * q i
      let b (i : ℕ) : K := Nat.casesOn i v c
      refine ⟨a+1,Nat.succ_le_succ ha,b,fun j hj => ?_⟩
      have eq : g a j = ∑ i ∈ range a, c i * g i j := by
        by_cases he : j = p
        · simp [he,zero]
        exact hc j (mem_erase.mpr ⟨he,hj⟩)
      simp only [g,mul_sub,sum_sub_distrib,← mul_assoc,← sum_mul] at eq
      rw [sum_range_succ']
      change f (a+1) j = (∑ i ∈ range a, c i * f (i+1) j) + v * f 0 j
      unfold v
      rw [sub_mul]
      exact (sub_eq_iff_eq_add.mp eq).trans (by ring)
    refine ⟨0,Nat.zero_le _,fun _ => 0,fun j hj => ?_⟩
    rw [sum_range_zero]
    exact Classical.byContradiction fun hne => nz ⟨j,hj,hne⟩

variable [AddCommGroup X] [Module K X]

/-- D generators suffice. They need not be linearly independent. -/
theorem dependence_of_generators (b : Fin D → X)
    (span : ∀ x, ∃ c : Fin D → K, x = ∑ j, c j • b j)
    (f : ℕ → X →ₗ[K] K) :
    ∃ a ≤ D, ∃ c : ℕ → K, ∀ x, f a x = ∑ i ∈ range a, c i * f i x := by
  obtain ⟨a,ha,c,hc⟩ := dependent (D := D) univ (by simp) (fun i j => f i (b j))
  refine ⟨a,ha,c,fun x => ?_⟩
  obtain ⟨u,hu⟩ := span x
  rw [hu]
  simp only [map_sum,map_smul,smul_eq_mul,mul_sum]
  rw [sum_comm (s := range a)]
  refine sum_congr rfl fun j _ => ?_
  rw [hc j (mem_univ j),mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem dependence (f : ℕ → (Fin D → K) →ₗ[K] K) :
    ∃ a ≤ D, ∃ c : ℕ → K, ∀ x, f a x = ∑ i ∈ range a, c i * f i x := by
  let b (i j : Fin D) : K := if i = j then 1 else 0
  apply dependence_of_generators b _ f
  intro x
  refine ⟨x,?_⟩
  funext j
  let ev : (Fin D → K) →ₗ[K] K :=
    { toFun := fun y => y j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change x j = ev (∑ i, x i • b i)
  rw [map_sum]
  simp [ev,b,mul_ite]

end SLC.RegularSigns.Polynomial
