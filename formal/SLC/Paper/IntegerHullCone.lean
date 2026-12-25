import SLC.Paper.IntegerHullKernel
import Mathlib.Data.Fintype.Option

/-!
# Small integral generators in a pointed cone

Assume the common kernel is zero. On a minimal nonzero face a small
kernel vector of the tight rows must point into the cone in one of
its two orientations. Subtract a maximal multiple and repeat. At most
one summand per inequality is needed, including redundant rows.
-/

namespace SLC.IntegerHull.Box
open Finset

variable {C I : Type} [Fintype C] [Fintype I]
  {M : I → C → ℤ} {H : ℕ} {x y : C → ℚ}

def Feasible (M : I → C → ℤ) (x : C → ℚ) := ∀ i, 0 ≤ value (M i) x

def Pointed (M : I → C → ℤ) := ∀ x, (∀ i, value (M i) x = 0) → x = 0

def active (M : I → C → ℤ) (x : C → ℚ) : Finset I :=
  univ.filter fun i => value (M i) x ≠ 0

theorem mem_active {i : I} : i ∈ active M x ↔ value (M i) x ≠ 0 := by simp [active]

private theorem cut (ok : Feasible M x) (flat : active M y ⊆ active M x)
    (pos : ∃ i, 0 < value (M i) y) :
    ∃ t : ℚ, 0 < t ∧ Feasible M (x - t • y) ∧ active M (x - t • y) ⊂ active M x := by
  let S := univ.filter fun i => 0 < value (M i) y
  obtain ⟨j,hj⟩ := pos
  let f (i : I) := value (M i) x / value (M i) y
  obtain ⟨k,hk,least⟩ := exists_min_image S f ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have p := (mem_filter.mp hk).2
  have mem : k ∈ active M x := flat (mem_active.mpr p.ne')
  have hp : 0 < f k := div_pos (lt_of_le_of_ne' (ok k) (mem_active.mp mem)) p
  refine ⟨f k,hp,fun i => ?_,?_,?_⟩
  · rw [map_sub,map_smul,smul_eq_mul,sub_nonneg]
    rcases lt_or_ge 0 (value (M i) y) with hi|hi
    · exact (le_div_iff₀ hi).mp (least i (mem_filter.mpr ⟨mem_univ _,hi⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos hp.le hi).trans (ok i)
  · intro i hi
    by_contra no
    have eq : value (M i) x = 0 := by_contra fun bad => no (mem_active.mpr bad)
    have ey : value (M i) y = 0 := by_contra fun bad => no (flat (mem_active.mpr bad))
    exact (mem_active.mp hi) (by rw [map_sub,map_smul,ey,eq,smul_zero,sub_zero])
  · intro sub
    apply mem_active.mp (sub mem)
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero]
    exact (div_mul_cancel₀ _ p.ne').symm

private theorem small_ray (height : ∀ i j, (M i j).natAbs ≤ H)
    (ok : Feasible M x) (ne : x ≠ 0) :
    ∃ u : C → ℤ, up u ≠ 0 ∧ (∀ j, (u j).natAbs ≤ radius (Fintype.card C) H) ∧
      Feasible M (up u) ∧ active M (up u) ⊆ active M x := by
  classical
  let S : Set (C → ℚ) := {y | Feasible M y ∧ y ≠ 0 ∧ active M y ⊆ active M x}
  obtain ⟨z,hz,least⟩ := Set.IsPWO.exists_minimalFor (fun y => (active M y).card) S
    (Set.isPWO_of_wellQuasiOrderedLE _) ⟨x,ok,ne,Subset.rfl⟩
  let T := univ.filter fun i => value (M i) z = 0
  obtain ⟨u,nu,small,kernel⟩ := small_kernel M height T z hz.2.1
    (fun _ hi => (mem_filter.mp hi).2)
  have sub : active M (up u) ⊆ active M z := by
    intro i hi
    exact mem_active.mpr fun e => (mem_active.mp hi) (kernel i (mem_filter.mpr ⟨mem_univ _,e⟩))
  by_cases good : Feasible M (up u)
  · exact ⟨u,nu,small,good,sub.trans hz.2.2⟩
  have neg : ∀ i, value (M i) (up u) ≤ 0 := by
    intro i
    by_contra! pos
    obtain ⟨t,ht,p,ss⟩ := cut hz.1 sub ⟨i,pos⟩
    have nz : z - t • up u ≠ 0 := by
      intro eq
      apply good
      intro j
      have l := hz.1 j
      rw [sub_eq_zero.mp eq,map_smul,smul_eq_mul] at l
      exact nonneg_of_mul_nonneg_right l ht
    have strict := card_lt_card ss
    exact strict.not_ge (least ⟨p,nz,ss.1.trans hz.2.2⟩ strict.le)
  have cast : up (-u) = -up u := by ext; simp [up]
  refine ⟨-u,by rw [cast]; exact neg_ne_zero.mpr nu,
    fun j => by simpa using small j,?_,?_⟩
  · intro i
    rw [cast,map_neg]
    exact neg_nonneg.mpr (neg i)
  · rw [cast]
    intro i hi
    exact hz.2.2 (sub (by simpa [mem_active] using hi))

/-- Small integer ray expansion with explicit length and height bounds. -/
theorem expansion (height : ∀ i j, (M i j).natAbs ≤ H)
    (det : Pointed M) (ok : Feasible M x) :
    ∃ (J : Type) (_ : Fintype J) (u : J → C → ℤ) (w : J → ℚ),
      Fintype.card J ≤ Fintype.card I ∧ (∀ j, Feasible M (up (u j))) ∧
      (∀ j i, (u j i).natAbs ≤ radius (Fintype.card C) H) ∧
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j • up (u j) = x := by
  suffices aux : ∀ m : ℕ, ∀ z, Feasible M z → (active M z).card ≤ m →
      ∃ (J : Type) (_ : Fintype J) (u : J → C → ℤ) (w : J → ℚ),
        Fintype.card J ≤ m ∧ (∀ j, Feasible M (up (u j))) ∧
        (∀ j i, (u j i).natAbs ≤ radius (Fintype.card C) H) ∧
        (∀ j, 0 ≤ w j) ∧ ∑ j, w j • up (u j) = z from
    aux _ x ok (card_le_univ _)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro z hz bound
    by_cases zero : z = 0
    · exact ⟨Empty,inferInstance,Empty.elim,Empty.elim,by simp,fun j => Empty.elim j,
        fun j => Empty.elim j,fun j => Empty.elim j,by simp [zero]⟩
    obtain ⟨a,ne,small,good,sub⟩ := small_ray height hz zero
    have pos : ∃ i, 0 < value (M i) (up a) := by
      by_contra! neg
      exact ne (det _ fun i => le_antisymm (neg i) (good i))
    obtain ⟨t,ht,p,ss⟩ := cut hz sub pos
    obtain ⟨J,inst,u,w,size,feas,h,hw,eq⟩ := ih _ ((card_lt_card ss).trans_le bound) _ p le_rfl
    let v : Option J → C → ℤ := fun i => Option.elim i a u
    let b : Option J → ℚ := fun i => Option.elim i t w
    refine ⟨Option J,inferInstance,v,b,?_,?_,?_,?_,?_⟩
    · rw [Fintype.card_option]
      exact (size.trans_lt ((card_lt_card ss).trans_le bound))
    · rintro (_|i)
      · exact good
      · exact feas i
    · rintro (_|i)
      · exact small
      · exact h i
    · rintro (_|i)
      · exact ht.le
      · exact hw i
    · rw [Fintype.sum_option]
      change t • up a + (∑ i, w i • up (u i)) = z
      rw [eq,add_sub_cancel]

end SLC.IntegerHull.Box
