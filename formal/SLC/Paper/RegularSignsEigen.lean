import SLC.Paper.RegularSignsRate
import SLC.Paper.RegularSignsSupport

/-!
# Admissibility of a finite positive critical rate

In a homogeneous window a separating functional grows by at least the
mass of the current nonnegative window. At a critical rate both possible
signs of this functional lead to contradictions. At depth zero the
polynomial alternative supplies exactly the desired separation.
-/

namespace SLC.RegularSigns.Rate
open Finset Polynomial

variable {I : Type} [Fintype I] {D : ℕ}
  {U V : I → (Fin D → ℝ) →ₗ[ℝ] ℝ} {r : ℝ}

def Feasible (U V : I → (Fin D → ℝ) →ₗ[ℝ] ℝ) (x y : Fin D → ℝ) : Prop :=
  ∀ i, 0 ≤ U i x + V i y

def NonnegativeRows (U V : I → (Fin D → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ j, ∃ i, (∀ x, U i x = x j) ∧ V i = 0

omit [Fintype I] in
theorem Feasible.nonnegative {x y : Fin D → ℝ} (h : Feasible U V x y)
    (rows : NonnegativeRows U V) : ∀ j, 0 ≤ x j := by
  intro j
  obtain ⟨i,hu,hv⟩ := rows j
  simpa only [hu,hv,LinearMap.zero_apply,add_zero] using h i

def Eigen (U V : I → (Fin D → ℝ) →ₗ[ℝ] ℝ) (r : ℝ) : Prop :=
  ∃ v, 1 ≤ mass D v ∧ Feasible U V v (r • v)

private theorem not_positive {x : ℕ → Fin D → ℝ} {f : (Fin D → ℝ) →ₗ[ℝ] ℝ}
    {C : ℝ} (cp : 1 < C) (norm : ∀ n, |f (x n)| ≤ C * mass D (x n))
    (growth : Subexponential x)
    (step : ∀ n, mass D (x n) ≤ f (x (n+1)) - f (x n)) (n : ℕ) : f (x n) ≤ 0 := by
  by_contra! hp
  have p := zero_lt_one.trans cp
  let R := 1 + C⁻¹
  have hr : 1 < R := lt_add_of_pos_right _ (inv_pos.mpr p)
  have lower (t : ℕ) (_ : n ≤ t) : R * f (x t) ≤ f (x (t+1)) := by
    have bd : C⁻¹ * f (x t) ≤ mass D (x t) :=
      (inv_mul_le_iff₀ p).mpr ((le_abs_self _).trans (norm t))
    unfold R
    rw [add_mul,one_mul]
    linarith only [bd,step t]
  obtain ⟨δ,hδ,N,hN⟩ := ratio_margin (H := fun t => f (x t))
    (zero_lt_one.trans hr) n hp lower
  obtain ⟨M,hM⟩ := growth f R hr _ (half_pos hδ)
  let k := N + M + 1
  have eq := (hN k (by unfold k; omega)).trans
    ((le_abs_self _).trans (hM k (by unfold k; omega)))
  exact (mul_lt_mul_of_pos_right (half_lt_self hδ)
    (monomial_pos (zero_lt_one.trans hr) 0 (by unfold k; omega : 0 < k))).not_ge eq

private theorem no_separation {x : ℕ → Fin D → ℝ}
    (nn : ∀ n j, 0 ≤ x n j) (crit : Critical (fun n => mass D (x n)) 1)
    (f : (Fin D → ℝ) →ₗ[ℝ] ℝ)
    (step : ∀ n, mass D (x n) ≤ f (x (n+1)) - f (x n)) : False := by
  obtain ⟨C,cp,b⟩ := functional_bound f
  have norm (n : ℕ) := b _ (nn n)
  have h := not_positive cp norm (crit.subexponential nn) step
  let s := 1 - C⁻¹
  have p := zero_lt_one.trans cp
  have sp : 0 < s := sub_pos.mpr (inv_lt_one_of_one_lt₀ cp)
  have small : s < 1 := sub_lt_self _ (inv_pos.mpr p)
  have decay (n : ℕ) : -f (x (n+1)) ≤ s * -f (x n) := by
    have bd : C⁻¹ * -f (x n) ≤ mass D (x n) :=
      (inv_mul_le_iff₀ p).mpr ((neg_le_abs _).trans (norm n))
    unfold s
    rw [sub_mul,one_mul]
    linarith only [bd,step n]
  apply crit.2.2 s sp small
  refine ⟨-f (x 0),neg_nonneg.mpr (h 0),fun n => ?_⟩
  have bound : -f (x n) ≤ -f (x 0) * s^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_left_comm]
      exact (decay n).trans (mul_le_mul_of_nonneg_left ih sp.le)
  linarith only [step n,h (n+1),bound]

theorem unit_eigen {x : ℕ → Fin D → ℝ}
    (run : ∀ n, Feasible U V (x n) (x (n+1))) (nn : ∀ n j, 0 ≤ x n j)
    (crit : Critical (fun n => mass D (x n)) 1) : Eigen U V 1 := by
  by_cases ok : ∃ b, Test U V (mass D) 0 b
  · obtain ⟨b,hz,big,edge⟩ := ok
    refine ⟨b 0,big,fun i => ?_⟩
    simpa only [hz,map_zero,add_zero,one_smul] using edge 0 le_rfl i
  obtain ⟨f,chain⟩ := failed_chain ok
  exact (no_separation nn crit (f 0) fun n => (chain _ _ (run n)).1).elim

noncomputable def normalize (r : ℝ) (x : ℕ → Fin D → ℝ) (n : ℕ) := r⁻¹ ^ n • x n

omit [Fintype I] in
theorem normalized_run {x : ℕ → Fin D → ℝ} (hr : 0 < r)
    (run : ∀ n, Feasible U V (x n) (x (n+1))) (n : ℕ) :
    Feasible U (fun i => r • V i) (normalize r x n) (normalize r x (n+1)) := by
  intro i
  simp only [normalize,LinearMap.smul_apply,map_smul,smul_eq_mul,pow_succ,← mul_assoc]
  rw [mul_assoc (r⁻¹ ^ n) r⁻¹ r,inv_mul_cancel₀ hr.ne',mul_one,← mul_add]
  exact mul_nonneg (pow_pos (inv_pos.mpr hr) _).le (run n i)

omit [Fintype I] in
theorem normalized_nonneg {x : ℕ → Fin D → ℝ} (hr : 0 < r)
    (nn : ∀ n j, 0 ≤ x n j) (n : ℕ) (j : Fin D) : 0 ≤ normalize r x n j :=
  mul_nonneg (pow_pos (inv_pos.mpr hr) _).le (nn _ _)

theorem critical_eigen {x : ℕ → Fin D → ℝ}
    (run : ∀ n, Feasible U V (x n) (x (n+1))) (nn : ∀ n j, 0 ≤ x n j)
    (crit : Critical (fun n => mass D (x n)) r) : Eigen U V r := by
  have h : Critical (fun n => mass D (normalize r x n)) 1 := by
    simpa only [normalize,map_smul,smul_eq_mul] using crit.normalized
  obtain ⟨v,big,e⟩ := unit_eigen (normalized_run crit.1 run) (normalized_nonneg crit.1 nn) h
  refine ⟨v,big,fun i => ?_⟩
  simpa only [one_smul,LinearMap.smul_apply,map_smul] using e i

end SLC.RegularSigns.Rate
