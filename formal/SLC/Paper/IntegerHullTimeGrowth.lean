import SLC.Paper.IntegerHullSupport

/-!
# Bounded letters exclude a finite dual obstruction

For weights u define G(u,t) = u B x_t. If u(A+B) + v B = 0,
then G(v,t) is the difference of two consecutive values of G(u,t),
up to a bounded letter. A linear dependence of the dual rows thus
gives a uniform bound on G(u₀,t), contradicting its positive drift.
-/

namespace SLC.IntegerHull.Runtime

open Finset

variable {I : Type} [Fintype I] {n : ℕ}

def Window (A B : I → QVec n →ₗ[ℚ] ℚ) (c : I → ℚ) (U : ℚ)
    (x : ℕ → QVec n) (l : ℕ) :=
  ∀ t < l, ∀ i, 0 ≤ A i (x t) + B i (x (t+1)) - c i ∧
    A i (x t) + B i (x (t+1)) - c i ≤ U

def Long (A B : I → QVec n →ₗ[ℚ] ℚ) (c : I → ℚ) (U : ℚ) :=
  ∀ l, ∃ x, Window A B c U x l

def test (A : I → QVec n →ₗ[ℚ] ℚ) (x : QVec n) : (I → ℚ) →ₗ[ℚ] ℚ where
  toFun u := ∑ i, u i * A i x
  map_add' u v := by simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' a u := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,mul_sum]

def Limited (A B : I → QVec n →ₗ[ℚ] ℚ) (c : I → ℚ) (U : ℚ) (u : I → ℚ) :=
  ∃ (D : ℕ) (K : ℚ), ∀ x l, Window A B c U x l → ∀ t, t+D ≤ l → |test B (x t) u| ≤ K

variable {A B : I → QVec n →ₗ[ℚ] ℚ} {c : I → ℚ} {U : ℚ} {u v : I → ℚ}

theorem Limited.step (h : Limited A B c U u)
    (rel : ∀ x, test (A+B) x u + test B x v = 0) : Limited A B c U v := by
  obtain ⟨D,K,bound⟩ := h
  let L := ∑ i, |u i| * (|c i| + U)
  refine ⟨D+1,K+K+L,fun x l win t ht => ?_⟩
  have letters : |test A (x t) u + test B (x (t+1)) u| ≤ L := by
    unfold test
    simp only [LinearMap.coe_mk,AddHom.coe_mk,← sum_add_distrib,← mul_add]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    obtain ⟨a,b⟩ := win t (by omega) i
    rw [abs_le]
    constructor <;> linarith only [a,b,le_abs_self (c i),neg_le_abs (c i)]
  have e := rel (x t)
  have plus : test (A+B) (x t) u = test A (x t) u + test B (x t) u := by
    simp [test,mul_add,sum_add_distrib]
  rw [plus] at e
  have h₁ := abs_le.mp (bound x l win t (by omega))
  have h₂ := abs_le.mp (bound x l win (t+1) (by omega))
  rw [abs_le] at letters ⊢
  constructor <;> linarith only [h₁,h₂,letters,e]

theorem Limited.no_growth (h : Limited A B c U u) (long : Long A B c U)
    (nn : ∀ i, 0 ≤ u i) (pos : 0 < ∑ i, u i * c i)
    (flat : ∀ x, test (A+B) x u = 0) : False := by
  obtain ⟨D,K,bound⟩ := h
  let p := ∑ i, u i * c i
  obtain ⟨m,hm⟩ := exists_nat_gt ((K+K) / p)
  obtain ⟨x,win⟩ := long (m+D)
  have inc (t : ℕ) (ht : t < m) : p ≤ test B (x (t+1)) u - test B (x t) u := by
    have le : p ≤ test A (x t) u + test B (x (t+1)) u := by
      simp only [test,LinearMap.coe_mk,AddHom.coe_mk,← sum_add_distrib,← mul_add]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (sub_nonneg.mp (win t (by omega) i).1) (nn i)
    have e : test A (x t) u + test B (x t) u = 0 := by
      simpa [test,mul_add,sum_add_distrib] using flat (x t)
    linarith only [e,le]
  have drift (t : ℕ) (ht : t ≤ m) : t*p ≤ test B (x t) u - test B (x 0) u := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.cast_succ]
      linarith only [ih (by omega),inc t ht]
  have first := abs_le.mp (bound _ _ win 0 (by omega))
  have last := abs_le.mp (bound _ _ win m le_rfl)
  linarith only [(div_lt_iff₀ pos).mp hm,first,last,drift m le_rfl]

theorem no_dual (long : Long A B c U) (u : ℕ → I → ℚ)
    (nn : ∀ i, 0 ≤ u 0 i) (pos : 0 < ∑ i, u 0 i * c i)
    (flat : ∀ x, test (A+B) x (u 0) = 0)
    (rec : ∀ j < Fintype.card I, ∀ x, test (A+B) x (u (j+1)) + test B x (u j) = 0) :
    False := by
  classical
  let s := Fintype.card I
  obtain ⟨a,_,⟨l,hl⟩,ann⟩ := null_vector (univ : Finset I) (univ : Finset (Fin (s+1)))
    (fun i j => u j.val i) (by simp [s])
  let S := univ.filter fun j => a j ≠ 0
  obtain ⟨m,hm,maximal⟩ := exists_max_image S Fin.val ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩⟩
  let w (j : ℕ) (i : Fin (s+1)) := if j ≤ i.val then a i • u (i.val-j) else 0
  let v (j : ℕ) := ∑ i, w j i
  have zero : v 0 = 0 := by
    funext i
    simpa [v,w,sum_apply] using ann i (mem_univ i)
  have step (j : ℕ) (x : QVec n) : test (A+B) x (v j) + test B x (v (j+1)) = 0 := by
    unfold v
    rw [map_sum,map_sum,← sum_add_distrib]
    apply sum_eq_zero
    intro i _
    rcases lt_trichotomy i.val j with lt|eq|gt
    · simp [w,not_le.mpr lt,show ¬ j+1 ≤ i.val by omega]
    · simp [w,eq,flat]
    · have small : i.val-(j+1) < Fintype.card I := by
        have b : i.val < Fintype.card I + 1 := i.isLt
        omega
      simp only [w,if_pos gt.le,if_pos (show j+1 ≤ i.val by omega),map_smul,smul_eq_mul]
      rw [show i.val-j = i.val-(j+1)+1 by omega,← mul_add,rec _ small,mul_zero]
  have limited (j : ℕ) : Limited A B c U (v j) := by
    induction j with
    | zero =>
      rw [zero]
      exact ⟨0,0,fun _ _ _ _ _ => by simp⟩
    | succ j ih => exact ih.step (step j)
  have last : v m.val = a m • u 0 := by
    unfold v
    rw [sum_eq_single m]
    · simp [w]
    · intro i _ ne
      by_cases z : a i = 0
      · simp [w,z]
      have lt := lt_of_le_of_ne (maximal i (mem_filter.mpr ⟨mem_univ _,z⟩))
        (fun eq => ne (Fin.ext eq))
      simp [w,not_le.mpr lt]
    · simp
  obtain ⟨D,K,h⟩ := limited m.val
  rw [last] at h
  have b : Limited A B c U (u 0) := by
    refine ⟨D,K / |a m|,fun x len win t ht => ?_⟩
    have lim := h x len win t ht
    rw [map_smul,smul_eq_mul,abs_mul,mul_comm] at lim
    exact (le_div_iff₀ (abs_pos.mpr (mem_filter.mp hm).2)).mpr lim
  exact b.no_growth long nn pos flat

end SLC.IntegerHull.Runtime
