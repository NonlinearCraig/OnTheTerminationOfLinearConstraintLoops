import SLC.Paper.IntegerHullCone
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-!
# Small integral numerators for a feasible rational system

Homogenize the inequalities and split each coordinate into two nonnegative
variables. A ray with positive scale exists since the original scale is one.
Its scale and all projected numerators have a bound independent of row count.
-/

namespace SLC.IntegerHull.Box
open Finset

namespace LP
variable {I C : Type} [Fintype C]

abbrev Col (C : Type) := Unit ⊕ C ⊕ C

def mat [DecidableEq C] (M : I → C → ℤ) (c : I → ℤ) : Col C ⊕ I → Col C → ℤ :=
  Sum.elim (fun j k => if j = k then 1 else 0)
    (fun i => Sum.elim (fun _ => -c i) (Sum.elim (M i) (-M i)))

def diff {R : Type} [Sub R] (x : Col C → R) (j : C) :=
  x (.inr (.inl j)) - x (.inr (.inr j))

def lift (x : C → ℚ) : Col C → ℚ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun j => max (x j) 0) (fun j => max (-x j) 0))

omit [Fintype C] in
theorem diff_lift (x : C → ℚ) : diff (lift x) = x := by
  funext j
  change max (x j) 0 - max (-x j) 0 = x j
  rcases le_total (x j) 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]

variable [DecidableEq C] (M : I → C → ℤ) (c : I → ℤ)

theorem unit (x : Col C → ℚ) (j : Col C) : value (mat M c (.inl j)) x = x j := by
  simp [mat,value_eq,ite_mul,apply_ite (fun q : ℤ => (q:ℚ))]

theorem iff_system (x : Col C → ℚ) :
    Feasible (mat M c) x ↔ (∀ j, 0 ≤ x j) ∧
      ∀ i, x (.inl ()) * c i ≤ ∑ j, (M i j : ℚ) * diff x j := by
  have eq (i : I) : value (mat M c (.inr i)) x =
      (∑ j, (M i j : ℚ) * diff x j) - x (.inl ()) * c i := by
    simp only [value_eq,mat,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Fintype.sum_unique,Pi.neg_apply,Int.cast_neg,neg_mul,sum_neg_distrib,
      diff,mul_sub,sum_sub_distrib]
    ring
  simp only [Feasible,Sum.forall,unit,eq,sub_nonneg]

end LP

/-- A common denominator and bounded integral numerators. -/
theorem small_feasible_bounded {I C : Type} [Fintype I] [Fintype C]
    (M : I → C → ℤ) (c : I → ℤ) (H : ℕ) (pos : 1 ≤ H)
    (hm : ∀ i j, (M i j).natAbs ≤ H) (hc : ∀ i, (c i).natAbs ≤ H)
    (feas : ∃ x : C → ℚ, ∀ i, (c i:ℚ) ≤ ∑ j, (M i j:ℚ) * x j) :
    ∃ q : ℕ, 0 < q ∧ q ≤ radius (2*Fintype.card C+1) H ∧
      ∃ u : C → ℤ, (∀ j, (u j).natAbs ≤ radius (2*Fintype.card C+1) H) ∧
        ∀ i, (q:ℚ) * c i ≤ ∑ j, (M i j:ℚ) * (u j:ℚ) := by
  classical
  obtain ⟨x,hx⟩ := feas
  have ok : Feasible (LP.mat M c) (LP.lift x) := by
    rw [LP.iff_system,LP.diff_lift]
    constructor
    · rintro (_|_|_)
      · exact zero_le_one
      all_goals exact le_max_right _ _
    simpa only [show LP.lift x (.inl ()) = 1 from rfl,one_mul] using hx
  have det : Pointed (LP.mat M c) := by
    intro y flat
    funext j
    exact (LP.unit M c y j).symm.trans (flat (.inl j))
  have height : ∀ i j, (LP.mat M c i j).natAbs ≤ H := by
    rintro (i|i) j
    · simp only [LP.mat,Sum.elim_inl]
      split <;> simp [pos]
    rcases j with _|j|j
    · simpa [LP.mat] using hc i
    · exact hm i j
    · simpa [LP.mat] using hm i j
  obtain ⟨J,inst,v,w,_,hv,dim,hw,eq⟩ := expansion height det ok
  have card : Fintype.card (LP.Col C) = 2*Fintype.card C+1 := by
    simp [LP.Col]
    omega
  rw [card] at dim
  have plus : ∃ k, 0 < v k (.inl ()) := by
    by_contra! no
    have e := congrFun eq (.inl ())
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at e
    have neg : LP.lift x (.inl ()) ≤ 0 := by
      rw [← e]
      exact sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw j)
        (by unfold up; exact_mod_cast no j)
    exact not_le.mpr (show (0:ℚ) < 1 by decide) neg
  obtain ⟨k,hk⟩ := plus
  obtain ⟨nonneg,rows⟩ := (LP.iff_system M c _).mp (hv k)
  have nn (j) : 0 ≤ v k j := by
    have hh : (0 : ℚ) ≤ v k j := nonneg j
    exact_mod_cast hh
  have small := dim k (.inl ())
  refine ⟨(v k (.inl ())).toNat,by omega,by omega,LP.diff (v k),?_,?_⟩
  · intro j
    unfold LP.diff
    have := dim k (.inr (.inl j))
    have := dim k (.inr (.inr j))
    have := nn (.inr (.inl j))
    have := nn (.inr (.inr j))
    omega
  intro i
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hk.le]
  simpa only [LP.diff,up,Int.cast_sub] using rows i

/-- A feasible system with integral data admits a small common denominator. -/
theorem small_feasible {I C : Type} [Fintype I] [Fintype C]
    (M : I → C → ℤ) (c : I → ℤ) (H : ℕ) (pos : 1 ≤ H)
    (hm : ∀ i j, (M i j).natAbs ≤ H) (hc : ∀ i, (c i).natAbs ≤ H)
    (feas : ∃ x : C → ℚ, ∀ i, (c i:ℚ) ≤ ∑ j, (M i j:ℚ) * x j) :
    ∃ q : ℕ, 0 < q ∧ q ≤ radius (2*Fintype.card C+1) H ∧
      ∃ u : C → ℤ, ∀ i, (q:ℚ) * c i ≤ ∑ j, (M i j:ℚ) * (u j:ℚ) := by
  obtain ⟨q,hq,size,u,_,valid⟩ := small_feasible_bounded M c H pos hm hc feas
  exact ⟨q,hq,size,u,valid⟩

end SLC.IntegerHull.Box
